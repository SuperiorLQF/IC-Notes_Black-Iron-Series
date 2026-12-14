# GPIO 按位更新：软件 RMW 与硬件 SET/CLR

## 1. 软件 Mask 方式

嵌入式 C/C++ 经常通过按位操作，独立修改 GPIO 输出寄存器中的某些 bit：

~~~cpp
// 将 mask 指定的 bit 置 1
GPIO_VAL |= gpio_set_mask;

// 将 mask 指定的 bit 清 0
GPIO_VAL &= ~gpio_clr_mask;
~~~

如果 \`GPIO_VAL\` 映射到 memory-mapped I/O（MMIO）寄存器，这两种复合赋值在语义上都包含三个步骤：

1. **Read**：读取寄存器原值。
2. **Modify**：与 mask 进行按位 OR 或 AND。
3. **Write**：将计算结果写回整个寄存器。

例如：

~~~cpp
// 置位
tmp = GPIO_VAL;
tmp = tmp | gpio_set_mask;
GPIO_VAL = tmp;

// 清零
tmp = GPIO_VAL;
tmp = tmp & ~gpio_clr_mask;
GPIO_VAL = tmp;
~~~

这就是 **Read-Modify-Write（RMW，读-改-写）**。

因此，虽然 C/C++ 源码中只写了一行 \`|=\` 或 \`&=\`，但它并不代表硬件只对目标 bit 执行了一次写操作。对于常见的 MMIO 实现，通常需要读取原值、计算后再写回；具体指令序列取决于处理器和编译器。

## 2. RMW 竞争：主程序与中断同时修改不同 bit

假设 GPIO 输出寄存器为 8 bit，初始值为：

~~~text
GPIO_VAL = 0000_0000
~~~

主程序希望将 bit[0] 置 1：

~~~cpp
// Main
GPIO_VAL |= (1U << 0);
~~~

中断服务程序（ISR）希望将 bit[7] 置 1：

~~~cpp
// ISR
GPIO_VAL |= (1U << 7);
~~~

虽然两个执行主体修改的是不同 bit，但仍然可能发生 RMW 竞争。

| 时刻 | 执行主体 | 操作 | 结果 |
|---|---|---|---|
| T0 | Main | 读取 GPIO_VAL | 读到 \`0000_0000\`，保存到临时值 |
| T1 | ISR | 中断打断 Main | Main 暂停 |
| T2 | ISR | 读取 GPIO_VAL | 读到 \`0000_0000\` |
| T3 | ISR | OR bit[7]，写回寄存器 | \`1000_0000\` |
| T4 | Main | 中断返回，继续使用之前读取的值 | 临时值仍是 \`0000_0000\` |
| T5 | Main | OR bit[0]，写回整个寄存器 | \`0000_0001\` |

最终结果：

~~~text
期望：1000_0001   // bit[7] 和 bit[0] 都置位
实际：0000_0001   // ISR 设置的 bit[7] 被覆盖
~~~

这称为 **Lost Update（更新丢失）**。

问题的根源不是两个执行主体修改了同一个 bit，而是它们对同一个寄存器执行 RMW。后写回的一方使用了过期的寄存器快照，覆盖了另一方已经完成的更新。

## 3. 硬件 SET/CLR 方式

为避免软件 RMW，外设可以为同一个状态寄存器提供独立的置位和清零接口：

| 寄存器 | 操作语义 | 软件操作 |
|---|---|---|
| GPIO_STA | 读取当前状态 | \`value = GPIO_STA;\` |
| GPIO_SET / GPIO_EN | 写 1：对应 bit 置 1；写 0：不影响 | \`GPIO_SET = mask;\` |
| GPIO_CLR | 写 1：对应 bit 清 0；写 0：不影响 | \`GPIO_CLR = mask;\` |

软件操作示例：

~~~cpp
// 将 GPIO bit[0] 置 1
GPIO_SET = (1U << 0);

// 将 GPIO bit[7] 清 0
GPIO_CLR = (1U << 7);

// 读取当前 GPIO 状态
uint32_t value = GPIO_STA;
~~~

这里的 SET/CLR 通常是同一个实际状态寄存器的命令接口或别名接口，不一定各自拥有独立的存储状态。

硬件内部可以根据写入的 mask 更新状态。例如：

~~~systemverilog
// 概念示例：同周期 SET/CLR 不同 bit 可以同时生效；
// 如果同一个 bit 同时 SET 和 CLR，则 CLR 优先。
always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n)
        gpio_sta <= '0;
    else
        gpio_sta <= (gpio_sta | set_mask) & ~clr_mask;
end
~~~

软件只需写入要修改的 bit mask，硬件负责保留其他 bit 的当前状态。软件不再需要读取状态寄存器、修改整字数据并写回。

## 4. 两种方式对比

| 对比项 | 软件 Mask（RMW） | 硬件 SET/CLR |
|---|---|---|
| 置位 | \`REG |= mask\` | \`REG_SET = mask\` |
| 清零 | \`REG &= ~mask\` | \`REG_CLR = mask\` |
| 软件是否需要先读原值 | 需要 | 不需要 |
| 典型访问过程 | 读、计算、写 | 写入命令 mask |
| 未选中 bit 的保留 | 软件依赖读到的原值 | 硬件更新逻辑负责保留 |
| RMW 覆盖风险 | 存在 | 可避免这类旧值整字回写问题 |
| 硬件实现成本 | 较低 | 需要额外接口和更新逻辑 |

## 5. 真实例子：STM32 GPIO 的 BSRR

STM32 的许多系列提供 \`BSRR\`（Bit Set/Reset Register）：

- \`BSRR[15:0]\`：写 1，将对应 GPIO 输出位置位。
- \`BSRR[31:16]\`：写 1，将对应 GPIO 输出位清零。
- 写 0 不影响对应 bit。

例如：

~~~cpp
// GPIO Pin 2 置位
GPIOx->BSRR = (1U << 2);

// GPIO Pin 2 清零
GPIOx->BSRR = (1U << (2 + 16));
~~~

这种接口允许软件通过一次寄存器写操作提交置位或清零请求，不需要先读取 ODR 再写回。具体寄存器定义和行为应以所使用 STM32 型号的参考手册为准。

## 6. 设计选择

- **普通软件配置寄存器**：如果只有软件单一执行主体修改，且没有硬件并发更新，普通 RW 寄存器配合软件 Mask 通常足够。
- **软件与硬件共同维护的状态寄存器**：可考虑 SET/CLR 或其他原子更新接口，避免软件 RMW 覆盖硬件更新。
- **中断 Pending / Status 状态**：常采用 W1C（Write 1 to Clear）语义。软件写 1 清除指定 bit，写 0 不影响其他 bit；不能把它当作普通 RW 寄存器进行 RMW。
- **多核或 ISR 并发访问**：还应结合临界区、锁、处理器原子指令及外设寄存器访问语义进行分析。

需要注意：

1. \`volatile\` 主要约束编译器对访问的优化，不会自动把 \`REG |= mask\` 变成原子操作。
2. 硬件 SET/CLR 可以避免软件旧值整字回写造成的覆盖，但不代表所有并发情形都自动安全。
3. 当软件 SET/CLR 与硬件事件可能同周期发生时，RTL 仍然需要明确优先级或冲突处理规则。

## 7. 核心结论

软件 Mask 解决的是“软件希望修改哪些 bit”；硬件 SET/CLR 进一步解决的是“如何在不读取旧值并整字写回的情况下，只更新指定 bit”。

**RMW 的风险来自旧值快照和整字写回；SET/CLR 的核心价值是将按 bit 更新做成硬件接口，避免这类 RMW 覆盖问题。**

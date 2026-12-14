# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős’s exponential lower bound conjecture for squarefree translation

## Original statement

    Does there exist a real constant $c>0$ such that for every sufficiently large positive integer $n$, the least admissible shift satisfies
    $$
    t_n>\exp(n^c)?
    $$

## Source or original work

    Paul Erdős, Some Unconventional Problems in Number Theory (1979), printed p. 69, Translation Properties, item 5. Conjectured lower bound in the squarefree example.

## Definitions and assumptions

    A positive integer is squarefree if it is divisible by no square of a prime. For a positive integer $n$, a positive integer $t$ is admissible if, for every $1\le a\le n$, the integers $a$ and $a+t$ are either both squarefree or are each divisible by the square of a prime. Such shifts exist for each $n$. Let $t_n$ be the least one.

## Source attribution

Authors: Paul Erdős

Location: Printed p. 69, Translation Properties, item 5, third paragraph, the conjectured squarefree lower bound.

Boon Suan Ho’s April 2026 note credits GPT-5.4 Pro for the argument and proves the lower bound. The October 2026 rewrite adds an elementary proof of a positive exponent in a smaller range.

Previous manuscript commit: `aeab19d9a8e395cd23a8c617ecc1775c15872afa`

## 中文题名

埃尔德什关于无平方因子数最小平移量的指数下界猜想

## 中文题面

是否存在实常数 $c>0$，使得每个充分大的正整数 $n$ 的最小合格平移量都满足
$$
t_n>\exp(n^c)?
$$

## 中文假设

如果正整数不被任何素数的平方整除，就称它为无平方因子数。给定正整数 $n$，若正整数 $t$ 使得对每个 $1\le a\le n$，$a$ 是无平方因子数当且仅当 $a+t$ 是无平方因子数，则称 $t$ 为合格平移量。对每个 $n$，这种平移量都存在。用 $t_n$ 表示其中最小的一个。

## 中文来源说明

保罗·埃尔德什，Some Unconventional Problems in Number Theory（1979 年），印刷页第 69 页，「平移性质」第 5 项。无平方因子数例子中的下界猜想。

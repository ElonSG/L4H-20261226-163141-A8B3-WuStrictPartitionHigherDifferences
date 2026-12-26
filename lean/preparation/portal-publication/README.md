# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Wu’s conjecture on zeros of higher differences of the strict partition counts

## Original statement

    Are the forward differences of the strict partition counts nonzero at every input for every order above twelve? In symbols, do all integers $r\ge 13$ and $m\ge 0$ satisfy
    
    $$D_r(m)\ne 0\,?$$

## Source or original work

    Chai Wah Wu proposed this conjecture in Gus Wiseman’s entry in December 2024. The December 2026 note by ckpxgfnksd-max treats orders thirteen to one hundred. The separate computation in trureturing issue 29599 is bounded in both variables. The Open Math Agents statement is by eltociear.

## Definitions and assumptions

    Let $q(m)$ count partitions of a nonnegative integer $m$ into distinct positive parts, ignoring order. Count the empty partition once, so $q(0)=1$. Define integer forward differences by
    
    $$D_0(m)=q(m),\qquad D_{r+1}(m)=D_r(m+1)-D_r(m).$$
    
    Position one in a row corresponds to $m=0$.

# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Paul D. Hanna’s OEIS A232695 parity conjecture from index 4

## Original statement

    Let $A(x)$ be the unique rational formal power series satisfying
    $$
    A(0)=1,\qquad A'(x)=A\bigl(x(A'(x))^5\bigr).
    $$
    Write $a(n)=n!\,[x^n]A(x)$ for the integer exponential generating function coefficients. Hanna conjectured that $2\mid a(n)$ for every $n\ge 4$.

## Source or original work

    Paul D. Hanna entered OEIS A232695 on November 27, 2013. The second congruence under CONJECTURES in COMMENTS reads “a(n) == 0 (mod 2) for n>=4.” The NAME and first EXAMPLE give the normalization and the exponential expansion.

## Definitions and assumptions

    The series belongs to $\mathbb{Q}[[x]]$, the derivative is formal, and the substitution is defined because $x(A'(x))^5$ has constant term zero. The Lean statement includes existence and uniqueness of the normalized solution, and represents the coefficients by $a\colon\mathbb{N}\to\mathbb{Z}$, with $n!\,[x^n]A(x)=a(n)$ in $\mathbb{Q}$ for all $n\ge 0$.

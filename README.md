# Physics

Formal proofs and notes on physics problems.

## Maxwell equilibria for five equal charges

Place five unit positive point charges at

```text
( 1,    0,      0   )
(-1/2,  √3/2,   0   )
(-1/2, -√3/2,   0   )
( 0,    0,      9/8 )
( 0,    0,     -9/8 )
```

This configuration has exactly **18 equilibria** in three-dimensional space
away from the charges. All 18 are nondegenerate. It gives a lower bound of 18
on the maximum for five equal positive charges, exceeding Maxwell's proposed
ceiling of 16.

- [Lean theorem](MathProver/Problems/MaxwellFiveEqualCharges/Proof.lean)
- [Formal statement and definitions](MathProver/Problems/MaxwellFiveEqualCharges/Statement.lean)

With Elan installed, run the following from the repository root to check the
proof. The repository pins Lean and Mathlib.

```sh
lake exe cache get
lake build
```

The formal statement is adapted from Formal Conjectures and retains its
[Apache 2.0 license](LICENSE-APACHE).

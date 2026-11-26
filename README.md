# OEIS Conjectures Verified in Lean 4

Machine-checked Lean 4 (v4.36.0 + Mathlib) proofs of open conjectures from the [On-Line Encyclopedia of Integer Sequences (OEIS)](https://oeis.org/).

Every theorem compiles with **zero `sorry`s** and depends exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Verified Results

### 1. OEIS [A211417](https://oeis.org/A211417) — Peter Bala's August 2025 Divisibility Conjectures
File: [`ConjecturesLean/OEIS_A211417.lean`](ConjecturesLean/OEIS_A211417.lean)

For Vasyunin's sporadic integral factorial ratio sequence
$$a(n) = \frac{(30n)!\, n!}{(15n)!\, (10n)!\, (6n)!},$$
we formally prove for all $n \in \mathbb{N}$:

| Theorem | Statement |
|---|---|
| `OEIS_A211417.a211417_dvd` | $(15n)!\,(10n)!\,(6n)! \mid (30n)!\,n!$ (Vasyunin's integrality) |
| `OEIS_A211417.bala_2n_add_1` | $(2n + 1) \mid 7\,a(n)$ |
| `OEIS_A211417.bala_3n_add_1` | $(3n + 1) \mid a(n)$ |
| `OEIS_A211417.bala_5n_add_1` | $(5n + 1) \mid a(n)$ |
| `OEIS_A211417.bala_combined` | $(2n + 1)(3n + 1)(5n + 1) \mid 42\,a(n)$ |

**Method:** Legendre's formula expresses $v_p(a(n)) = \sum_{k \ge 1} f(n / p^k)$ via the 1-periodic step function $f(x) = \lfloor 30x \rfloor + \lfloor x \rfloor - \lfloor 15x \rfloor - \lfloor 10x \rfloor - \lfloor 6x \rfloor \in \{0, 1\}$. Divisibility $p^k \mid (cn+1)$ places $\{n/p^k\}$ directly in $f = 1$ intervals for all sufficiently large $p^k$, while the $f = 1$ window $[1/30, 1/5)$ supplies guaranteed tail carries for $p \in \{2, 3, 5\}$.

---

### 2. OEIS [A291697](https://oeis.org/A291697) — Peter Bala's April 2023 Congruence & Supercongruence Conjectures
File: [`ConjecturesLean/OEIS_A291697.lean`](ConjecturesLean/OEIS_A291697.lean)

For the formal power series diagonal
$$a(n) = [x^n] \prod_{k \ge 0} \left(\frac{1 + x^{2k+1}}{1 - x^{2k+1}}\right)^n,$$
we formally prove:

| Theorem | Statement |
|---|---|
| `OEIS_A291697.one_sub_X_pow_mul_thetaFactor` | $(1 - X^d) \cdot \text{thetaFactor}(d) = 1 + X^d$ in $\mathbb{Z}[[X]]$ for $d \ge 1$ |
| `OEIS_A291697.a291697_prod_stable` | $[x^n] \prod_{k < N} \left(\frac{1+x^{2k+1}}{1-x^{2k+1}}\right)^n = a(n)$ for all $N \ge n$ |
| `OEIS_A291697.bala_gauss_congruence` | $a(np^k) \equiv a(np^{k-1}) \pmod{p^k}$ for all primes $p$, $n \in \mathbb{N}$, $k \ge 1$ |
| `OEIS_A291697.bala_supercongruence` | $a(p) \equiv 2p + 2 \pmod{p^3}$ for all primes $p \ge 5$ |

**Method:**
- *Gauss congruences:* Frobenius congruence $H(X)^p \equiv H(X^p) \pmod p$ lifted by induction to $H(X)^{p^k} \equiv H(X^p)^{p^{k-1}} \pmod{p^k}$ in $\mathbb{Z}[[X]]$.
- *Mod $p^3$ supercongruence:* Writing $\left(\frac{1+Y}{1-Y}\right)^p = 1 + \sum_{m \ge 1} c_m Y^m$, we prove $p \mid c_m$ for all $1 \le m < p$ and $p^2 \mid c_m$ for all even $2 \le m < p$. Parity preservation under odd substitutions $Y = X^{2k+1}$ makes $[X^p]$ additive modulo $p^3$, reducing to $a(p) \equiv 2p + c_p \pmod{p^3}$. Finally, $c_p \equiv 2 \pmod{p^3}$ combines a self-contained polynomial proof of Wolstenholme's theorem (`wolstenholme`) with alternating inverse-square cancellation modulo $p$ (`middle_sum_dvd_prime_cube`).

---

## Building & Verifying

Requires [elan](https://github.com/leanprover/elan) (Lean 4 toolchain manager).

```bash
lake exe cache get
lake build
lake env lean ConjecturesLean/VerifyAxioms.lean
```

Expected output of the axiom audit:
```text
'OEIS_A211417.a211417_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'OEIS_A211417.bala_2n_add_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'OEIS_A211417.bala_3n_add_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'OEIS_A211417.bala_5n_add_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'OEIS_A211417.bala_combined' depends on axioms: [propext, Classical.choice, Quot.sound]
'OEIS_A291697.one_sub_X_pow_mul_thetaFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
'OEIS_A291697.a291697_prod_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'OEIS_A291697.bala_gauss_congruence' depends on axioms: [propext, Classical.choice, Quot.sound]
'OEIS_A291697.bala_supercongruence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

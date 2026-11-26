import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# OEIS A291697: Peter Bala's April 2023 Conjectures

We consider the integer sequence OEIS A291697 defined by the formal power series
infinite product:
  `a(n) = [x^n] ∏_{k ≥ 0} ((1 + x^(2k+1)) / (1 - x^(2k+1)))^n`

We formally prove:
1. Stability of the finite truncation `∏_{k < N} ((1 + x^(2k+1))/(1 - x^(2k+1)))^n`
   at coefficient `x^n` for all `N ≥ n`, matching the infinite product.
2. **Peter Bala's Gauss Congruence Conjecture (April 18, 2023):**
   For every prime `p`, every `n : ℕ`, and every `k ≥ 1`,
     `a(n * p^k) ≡ a(n * p^(k-1)) [ZMOD p^k]`.
3. **Peter Bala's Supercongruence Conjecture (April 18, 2023):**
   For every prime `p ≥ 5`,
     `a(p) ≡ 2 * p + 2 [ZMOD p^3]`.
-/

namespace OEIS_A291697

open Finset PowerSeries

/-! ### 1. Power series definitions and basic algebra -/

/-- The geometric series `1 / (1 - X) = ∑_{m ≥ 0} X^m` in `ℤ[[X]]`. -/
noncomputable def oneSubXInv : PowerSeries ℤ :=
  PowerSeries.mk fun _ => 1

lemma coeff_oneSubXInv (m : ℕ) : PowerSeries.coeff m oneSubXInv = 1 := by
  simp [oneSubXInv]

lemma one_sub_X_mul_oneSubXInv : (1 - PowerSeries.X) * oneSubXInv = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub]
  cases m with
  | zero => simp [coeff_oneSubXInv]
  | succ k => simp [coeff_oneSubXInv, PowerSeries.coeff_succ_X_mul]

/-- Substitution `F(X) ↦ F(X^d)` on `ℤ[[X]]` for `d ≥ 1`. -/
noncomputable def expandPS (d : ℕ) (F : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if d ∣ m then PowerSeries.coeff (m / d) F else 0

lemma coeff_expandPS (d : ℕ) (F : PowerSeries ℤ) (m : ℕ) :
    PowerSeries.coeff m (expandPS d F) =
      if d ∣ m then PowerSeries.coeff (m / d) F else 0 := by
  simp [expandPS]

lemma coeff_mul_expandPS (d : ℕ) (hd : 0 < d) (F : PowerSeries ℤ) (m : ℕ) :
    PowerSeries.coeff (m * d) (expandPS d F) = PowerSeries.coeff m F := by
  rw [coeff_expandPS, if_pos (dvd_mul_left d m), Nat.mul_div_cancel m hd]

lemma expandPS_one (d : ℕ) (hd : 0 < d) : expandPS d 1 = 1 := by
  ext m
  rw [coeff_expandPS]
  cases m with
  | zero => simp
  | succ k =>
    by_cases h : d ∣ k + 1
    · rw [if_pos h]
      have hpos : 0 < (k + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) h) hd
      simp [PowerSeries.coeff_one, hpos.ne']
    · simp [h, PowerSeries.coeff_one]

lemma expandPS_add (d : ℕ) (F G : PowerSeries ℤ) :
    expandPS d (F + G) = expandPS d F + expandPS d G := by
  ext m
  simp only [map_add, coeff_expandPS]
  split_ifs <;> simp

lemma expandPS_mul (d : ℕ) (hd : 0 < d) (F G : PowerSeries ℤ) :
    expandPS d (F * G) = expandPS d F * expandPS d G := by
  ext m
  rw [coeff_expandPS]
  by_cases hdm : d ∣ m
  · rw [if_pos hdm, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    obtain ⟨q, rfl⟩ := hdm
    rw [Nat.mul_div_cancel_left q hd]
    let img := (Finset.antidiagonal q).image (fun y : ℕ × ℕ => (d * y.1, d * y.2))
    have himg_sub : img ⊆ Finset.antidiagonal (d * q) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [Finset.mem_antidiagonal] at hy ⊢
      rw [← mul_add, hy]
    have hzero : ∀ x ∈ Finset.antidiagonal (d * q), x ∉ img →
        PowerSeries.coeff x.1 (expandPS d F) * PowerSeries.coeff x.2 (expandPS d G) = 0 := by
      intro x hx hnot
      rw [Finset.mem_antidiagonal] at hx
      rw [coeff_expandPS, coeff_expandPS]
      by_cases h1 : d ∣ x.1
      · by_cases h2 : d ∣ x.2
        · exfalso
          apply hnot
          obtain ⟨a, ha⟩ := h1
          obtain ⟨b, hb⟩ := h2
          refine Finset.mem_image.mpr ⟨(a, b), ?_, ?_⟩
          · rw [Finset.mem_antidiagonal]
            have : d * (a + b) = d * q := by linarith
            exact Nat.eq_of_mul_eq_mul_left hd this
          · ext <;> simp [ha, hb]
        · simp [h1, h2]
      · simp [h1]
    rw [← Finset.sum_subset himg_sub hzero]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro y _
      rw [coeff_expandPS, coeff_expandPS, if_pos (dvd_mul_right d y.1),
          if_pos (dvd_mul_right d y.2), Nat.mul_div_cancel_left _ hd,
          Nat.mul_div_cancel_left _ hd]
    · intro y1 _ y2 _ heq
      simp only [Prod.mk.injEq] at heq
      ext
      · exact Nat.eq_of_mul_eq_mul_left hd heq.1
      · exact Nat.eq_of_mul_eq_mul_left hd heq.2
  · rw [if_neg hdm, PowerSeries.coeff_mul]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_expandPS, coeff_expandPS]
    by_cases h1 : d ∣ x.1
    · have h2 : ¬ d ∣ x.2 := fun h2 => hdm (hx ▸ dvd_add h1 h2)
      simp [h1, h2]
    · simp [h1]

lemma expandPS_pow (d : ℕ) (hd : 0 < d) (F : PowerSeries ℤ) (k : ℕ) :
    expandPS d (F ^ k) = (expandPS d F) ^ k := by
  induction k with
  | zero => simp [expandPS_one d hd]
  | succ k ih => rw [pow_succ, pow_succ, expandPS_mul d hd, ih]

/-- The factor `(1 + X^d) / (1 - X^d) = 1 + 2 X^d + 2 X^(2d) + ...` in `ℤ[[X]]`. -/
noncomputable def thetaFactor (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 1 else if d ∣ m then 2 else 0

lemma thetaFactor_eq_expand (d : ℕ) (hd : 0 < d) :
    thetaFactor d = expandPS d (thetaFactor 1) := by
  ext m
  rw [coeff_expandPS]
  simp only [thetaFactor, coeff_mk]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [if_neg hm0]
    by_cases hdm : d ∣ m
    · rw [if_pos hdm, if_pos hdm]
      have hpos : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm) hd).ne'
      simp [hpos]
    · simp [hdm]

lemma one_sub_X_pow_mul_thetaFactor (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.X ^ d) * thetaFactor d = 1 + PowerSeries.X ^ d := by
  ext m
  rw [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  have hXd : PowerSeries.coeff m (PowerSeries.X ^ d * thetaFactor d) =
      if d ≤ m then PowerSeries.coeff (m - d) (thetaFactor d) else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
  rw [hXd]
  simp only [thetaFactor, coeff_mk]
  by_cases hm0 : m = 0
  · subst hm0
    have hnd : ¬ d ≤ 0 := by omega
    simp [hnd, hd.ne]
  · by_cases hmd : m = d
    · subst hmd; simp [hm0]
    · have h1 : (if m = 0 then (1 : ℤ) else 0) = 0 := if_neg hm0
      have h2 : (if m = d then (1 : ℤ) else 0) = 0 := if_neg hmd
      rw [h1, h2, zero_add]
      by_cases hle : d ≤ m
      · have hsub0 : m - d ≠ 0 := by omega
        rw [if_neg hm0, if_pos hle, if_neg hsub0]
        have hdvd_iff : d ∣ m - d ↔ d ∣ m :=
          ⟨fun h => (Nat.dvd_sub_self_right.mp h).resolve_right (by omega),
           fun h => Nat.dvd_sub_self_right.mpr (Or.inl h)⟩
        simp only [hdvd_iff]
        split_ifs <;> ring
      · have hndvd : ¬ d ∣ m := fun h => hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h)
        simp [hm0, hle, hndvd]

lemma thetaFactor_one_eq : thetaFactor 1 = 1 + 2 * (PowerSeries.X * oneSubXInv) := by
  ext m
  cases m with
  | zero => simp [thetaFactor]
  | succ k =>
    simp [thetaFactor, coeff_oneSubXInv, PowerSeries.coeff_succ_X_mul]

lemma thetaFactor_one_eq_mul : thetaFactor 1 = (1 + PowerSeries.X) * oneSubXInv := by
  have h1 := one_sub_X_pow_mul_thetaFactor 1 (by decide)
  rw [pow_one] at h1
  calc thetaFactor 1 = 1 * thetaFactor 1 := (one_mul _).symm
    _ = (oneSubXInv * (1 - PowerSeries.X)) * thetaFactor 1 := by
      rw [mul_comm oneSubXInv, one_sub_X_mul_oneSubXInv]
    _ = oneSubXInv * ((1 - PowerSeries.X) * thetaFactor 1) := mul_assoc _ _ _
    _ = oneSubXInv * (1 + PowerSeries.X) := by rw [h1]
    _ = (1 + PowerSeries.X) * oneSubXInv := mul_comm _ _

/-- Truncated product `∏_{k < N} ((1 + X^(2k+1)) / (1 - X^(2k+1)))^n`. -/
noncomputable def a291697Prod (N n : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.range N, (thetaFactor (2 * k + 1)) ^ n

/-- **OEIS A291697**: `a(n) = [x^n] ∏_{k ≥ 0} ((1 + x^(2k+1)) / (1 - x^(2k+1)))^n`. -/
noncomputable def a291697 (n : ℕ) : ℤ :=
  PowerSeries.coeff n (a291697Prod n n)

/-! ### 2. Infinite-product stability -/

private lemma coeff_eq_of_unit_tail {n : ℕ} {P Q : PowerSeries ℤ}
    (hQ0 : PowerSeries.coeff 0 Q = 1)
    (hQ : ∀ j, 1 ≤ j → j ≤ n → PowerSeries.coeff j Q = 0)
    (m : ℕ) (hm : m ≤ n) :
    PowerSeries.coeff m (P * Q) = PowerSeries.coeff m P := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (m, 0)]
  · simp [hQ0]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    have hx2 : x.2 ≠ 0 := by
      intro h0
      apply hne
      ext
      · omega
      · exact h0
    have hle : x.2 ≤ n := by omega
    rw [hQ x.2 (by omega) hle, mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.mpr (add_zero m))

private lemma thetaFactor_pow_tail {n d r : ℕ} (hd : n < d) :
    PowerSeries.coeff 0 ((thetaFactor d) ^ r) = 1 ∧
      ∀ j, 1 ≤ j → j ≤ n → PowerSeries.coeff j ((thetaFactor d) ^ r) = 0 := by
  have hdpos : 0 < d := by omega
  rw [thetaFactor_eq_expand d hdpos, ← expandPS_pow d hdpos]
  constructor
  · rw [coeff_expandPS, if_pos (dvd_zero d), Nat.zero_div]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [thetaFactor]
  · intro j hj1 hjn
    rw [coeff_expandPS]
    have hndvd : ¬ d ∣ j := fun h => by
      have := Nat.le_of_dvd (by omega) h
      omega
    simp [hndvd]

theorem a291697_prod_stable (n N : ℕ) (hN : n ≤ N) :
    PowerSeries.coeff n (a291697Prod N n) = a291697 n := by
  have hgen : ∀ M, n ≤ M → ∀ m ≤ n,
      PowerSeries.coeff m (a291697Prod M n) = PowerSeries.coeff m (a291697Prod n n) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => intro m _; rfl
    | succ M hMn ih =>
      intro m hm
      unfold a291697Prod
      rw [Finset.prod_range_succ]
      have htail := thetaFactor_pow_tail (n := n) (d := 2 * M + 1) (r := n) (by omega)
      rw [coeff_eq_of_unit_tail htail.1 htail.2 m hm]
      exact ih m hm
  exact hgen N hN n le_rfl

/-! ### 3. Part B: Peter Bala's Gauss Congruence Conjecture -/

/-- Congruence modulo `M` coefficient-by-coefficient in `ℤ[[X]]`. -/
def CongPS (M : ℤ) (A B : PowerSeries ℤ) : Prop :=
  ∀ m : ℕ, M ∣ PowerSeries.coeff m (A - B)

lemma congPS_iff_exists (M : ℤ) (A B : PowerSeries ℤ) :
    CongPS M A B ↔ ∃ C : PowerSeries ℤ, A = B + PowerSeries.C M * C := by
  constructor
  · intro h
    refine ⟨PowerSeries.mk fun m => PowerSeries.coeff m (A - B) / M, ?_⟩
    ext m
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    have hdvd := h m
    have hmul : M * (PowerSeries.coeff m (A - B) / M) = PowerSeries.coeff m (A - B) :=
      Int.mul_ediv_cancel' hdvd
    rw [hmul, map_sub]
    ring
  · rintro ⟨C, rfl⟩ m
    rw [add_sub_cancel_left, PowerSeries.coeff_C_mul]
    exact dvd_mul_right M _

lemma congPS_pow_lift {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) {A B : PowerSeries ℤ}
    (h : CongPS ((p : ℤ) ^ k) A B) :
    CongPS ((p : ℤ) ^ (k + 1)) (A ^ p) (B ^ p) := by
  rw [congPS_iff_exists] at h
  obtain ⟨C, rfl⟩ := h
  intro m
  have hbin : (B + PowerSeries.C ((p : ℤ) ^ k) * C) ^ p - B ^ p =
      ∑ j ∈ Finset.Ico 1 (p + 1),
        (PowerSeries.C ((p : ℤ) ^ k) * C) ^ j * B ^ (p - j) * (p.choose j : PowerSeries ℤ) := by
    rw [add_comm B, add_pow]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
    · intro j1 _ j2 _ heq; omega
    · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
      exact ⟨j - 1, by omega, by omega⟩
    · intro j _; rfl
  rw [hbin, map_sum]
  apply Finset.dvd_sum
  intro j hj
  simp only [Finset.mem_Ico] at hj
  have hterm : (PowerSeries.C ((p : ℤ) ^ k) * C) ^ j * B ^ (p - j) * (p.choose j : PowerSeries ℤ) =
      PowerSeries.C (((p : ℤ) ^ k) ^ j * (p.choose j : ℤ)) * (C ^ j * B ^ (p - j)) := by
    rw [mul_pow, ← map_pow, map_mul, map_natCast]
    ring
  rw [hterm, PowerSeries.coeff_C_mul]
  apply dvd_mul_of_dvd_left
  by_cases hjp : j = p
  · rw [hjp, ← pow_mul]
    have hexp : k + 1 ≤ k * p := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hexp) _
  · have hlt : j < p := by omega
    have hcho : (p : ℤ) ∣ (p.choose j : ℤ) := by
      exact_mod_cast hp.dvd_choose_self (by omega) hlt
    have hpow : (p : ℤ) ^ k ∣ ((p : ℤ) ^ k) ^ j := by
      rw [← pow_mul]
      exact pow_dvd_pow (p : ℤ) (Nat.le_mul_of_pos_right k (by omega))
    rw [pow_succ]
    exact mul_dvd_mul hpow hcho

/-- Two power series agreeing up to degree `m` have identical `r`-th powers up to degree `m`. -/
private lemma coeff_pow_eq_of_coeff_eq {R : Type*} [CommRing R]
    {F G : PowerSeries R} {m : ℕ}
    (hFG : ∀ i ≤ m, PowerSeries.coeff i F = PowerSeries.coeff i G)
    (r : ℕ) :
    ∀ i ≤ m, PowerSeries.coeff i (F ^ r) = PowerSeries.coeff i (G ^ r) := by
  induction r with
  | zero => intro i _; simp
  | succ r ih =>
    intro i hi
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [ih x.1 (by omega), hFG x.2 (by omega)]

/-- Frobenius congruence in `ℤ[[X]]`: `H(X)^p ≡ H(X^p) (mod p)`. -/
lemma congPS_frobenius (p : ℕ) (hp : p.Prime) (H : PowerSeries ℤ) :
    CongPS (p : ℤ) (H ^ p) (expandPS p H) := by
  have : Fact p.Prime := ⟨hp⟩
  have hCharPS : CharP (PowerSeries (ZMod p)) p := by
    constructor
    intro n
    constructor
    · intro h
      have h0 := congr_arg (PowerSeries.coeff 0) h
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_natCast, map_zero] at h0
      exact (ZMod.natCast_eq_zero_iff n p).mp h0
    · intro hdvd
      ext k
      have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hdvd
      have hC : (n : PowerSeries (ZMod p)) = PowerSeries.C (n : ZMod p) := by simp
      rw [hC, hn0, map_zero]
  have : ExpChar (PowerSeries (ZMod p)) p := ExpChar.prime hp
  intro m
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let castMap : PowerSeries ℤ →+* PowerSeries (ZMod p) :=
    PowerSeries.map (Int.castRingHom (ZMod p))
  have hcast : ∀ F : PowerSeries ℤ, ∀ n,
      ((PowerSeries.coeff n F : ℤ) : ZMod p) = PowerSeries.coeff n (castMap F) := by
    intro F n
    simp [castMap]
  rw [map_sub, Int.cast_sub, hcast, hcast, map_pow]
  -- Truncate `castMap H` to degree `m`
  let Hm : PowerSeries (ZMod p) :=
    ∑ i ∈ Finset.range (m + 1), PowerSeries.C (PowerSeries.coeff i (castMap H)) *
      (PowerSeries.X : PowerSeries (ZMod p)) ^ i
  have hHm_agree : ∀ i ≤ m,
      PowerSeries.coeff i (castMap H) = PowerSeries.coeff i Hm := by
    intro i hi
    simp only [Hm, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [hbi.symm]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  rw [coeff_pow_eq_of_coeff_eq hHm_agree p m le_rfl]
  -- Expand `Hm ^ p` using Freshman's dream in `PowerSeries (ZMod p)`
  have hFrob : Hm ^ p =
      ∑ i ∈ Finset.range (m + 1),
        PowerSeries.C (PowerSeries.coeff i (castMap H)) *
          (PowerSeries.X : PowerSeries (ZMod p)) ^ (i * p) := by
    simp only [Hm]
    rw [sum_pow_char]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, ← map_pow, ← pow_mul, ZMod.pow_card]
  -- Cleanly compute coeff m of `Hm ^ p` vs `castMap (expandPS p H)`
  rw [hFrob]
  simp only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rw [← hcast, coeff_expandPS]
  by_cases hpm : p ∣ m
  · rw [if_pos hpm, hcast]
    obtain ⟨q, rfl⟩ := hpm
    rw [Nat.mul_div_cancel_left q hp.pos]
    rw [Finset.sum_eq_single q]
    · simp [mul_comm]
    · intro b _ hbq
      have hne : p * q ≠ b * p := by
        intro heq
        apply hbq
        have : q * p = b * p := by linarith
        exact (Nat.eq_of_mul_eq_mul_right hp.pos this).symm
      simp [hne]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      have hp1 : 1 ≤ p := hp.pos
      nlinarith
  · rw [if_neg hpm, Int.cast_zero, sub_zero]
    apply Finset.sum_eq_zero
    intro b _
    have hne : m ≠ b * p := fun heq => hpm ⟨b, by linarith⟩
    simp [hne]

lemma congPS_pow_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (H : PowerSeries ℤ) :
    CongPS ((p : ℤ) ^ k) (H ^ (p ^ k)) ((expandPS p H) ^ (p ^ (k - 1))) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simpa using congPS_frobenius p hp H
  | succ k hk ih =>
    have h1 : H ^ (p ^ (k + 1)) = (H ^ (p ^ k)) ^ p := by rw [pow_succ, pow_mul]
    have h2 : (expandPS p H) ^ (p ^ k) = ((expandPS p H) ^ (p ^ (k - 1))) ^ p := by
      rw [← pow_mul]
      congr 1
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [Nat.add_sub_cancel, h1, h2]
    exact congPS_pow_lift hp hk ih

/-- **Peter Bala's Gauss Congruence Conjecture for OEIS A291697 (April 18, 2023):**
For every prime `p`, `n : ℕ`, and `k ≥ 1`,
`a(n * p^k) ≡ a(n * p^(k-1)) [ZMOD p^k]`. -/
theorem bala_gauss_congruence (p n k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    a291697 (n * p ^ k) ≡ a291697 (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ k] := by
  let N := n * p ^ k
  let F : PowerSeries ℤ := ∏ j ∈ Finset.range N, thetaFactor (2 * j + 1)
  let H : PowerSeries ℤ := F ^ n
  have hF_pow : ∀ r : ℕ, a291697Prod N r = F ^ r := by
    intro r
    unfold a291697Prod
    rw [Finset.prod_pow]
  have h1 : a291697 (n * p ^ k) = PowerSeries.coeff (n * p ^ k) (H ^ (p ^ k)) := by
    unfold a291697
    rw [hF_pow (n * p ^ k), pow_mul]
  have hle : n * p ^ (k - 1) ≤ N := by
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right hp.pos (Nat.sub_le k 1)
  have h2 : a291697 (n * p ^ (k - 1)) =
      PowerSeries.coeff (n * p ^ k) ((expandPS p H) ^ (p ^ (k - 1))) := by
    rw [← a291697_prod_stable (n * p ^ (k - 1)) N hle]
    rw [hF_pow (n * p ^ (k - 1)), pow_mul]
    rw [← expandPS_pow p hp.pos H (p ^ (k - 1))]
    have hidx : n * p ^ k = (n * p ^ (k - 1)) * p := by
      rw [mul_assoc]
      congr 1
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hidx, coeff_mul_expandPS p hp.pos]
  rw [Int.modEq_iff_dvd, h1, h2]
  have hcong := congPS_pow_prime_pow p k hp hk H (n * p ^ k)
  rw [map_sub] at hcong
  have hneg : -(PowerSeries.coeff (n * p ^ k) (H ^ p ^ k) -
      PowerSeries.coeff (n * p ^ k) (expandPS p H ^ p ^ (k - 1))) =
      PowerSeries.coeff (n * p ^ k) (expandPS p H ^ p ^ (k - 1)) -
      PowerSeries.coeff (n * p ^ k) (H ^ p ^ k) := by ring
  rw [← hneg]
  exact dvd_neg.mpr hcong

/-! ### 4. Part A: Peter Bala's Mod `p^3` Supercongruence Conjecture -/

/-- Exact coefficient of `oneSubXInv ^ r` for `r ≥ 1`: `[X^s] (1 - X)^(-r) = (r + s - 1).choose s`. -/
lemma coeff_oneSubXInv_pow (r : ℕ) (hr : 1 ≤ r) (s : ℕ) :
    PowerSeries.coeff s (oneSubXInv ^ r) = ((r + s - 1).choose s : ℤ) := by
  induction r, hr using Nat.le_induction generalizing s with
  | base =>
    simp [coeff_oneSubXInv]
  | succ r hr ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hsum : ∑ x ∈ Finset.antidiagonal s,
        PowerSeries.coeff x.1 (oneSubXInv ^ r) * PowerSeries.coeff x.2 oneSubXInv =
        ∑ i ∈ Finset.range (s + 1), ((r + i - 1).choose i : ℤ) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (oneSubXInv ^ r) * PowerSeries.coeff j oneSubXInv)]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i, coeff_oneSubXInv, mul_one]
    rw [hsum]
    -- Hockey-stick identity: ∑_{i ≤ s} C(r - 1 + i, i) = C(r + s, s)
    clear hsum ih
    induction s with
    | zero => simp
    | succ s ihs =>
      rw [Finset.sum_range_succ, ihs]
      have h1 : r + (s + 1) - 1 = (r - 1) + (s + 1) := by omega
      have h2 : r + 1 + (s + 1) - 1 = (r + s) + 1 := by omega
      have h3 : r + 1 + s - 1 = r + s := by omega
      rw [h1, h2, h3]
      have hchoose : (r + s + 1).choose (s + 1) = (r + s).choose s + (r + s).choose (s + 1) :=
        Nat.choose_succ_succ (r + s) s
      have heq : (r - 1) + (s + 1) = r + s := by omega
      rw [heq, hchoose]
      push_cast
      ring

/-- First explicit formula for `c_m = [X^m] ((1 + X)/(1 - X))^p` (for `1 ≤ m`). -/
lemma coeff_thetaFactor_one_pow_eq_sum_r (p m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff m ((thetaFactor 1) ^ p) =
      ∑ r ∈ Finset.Icc 1 (min p m),
        (p.choose r : ℤ) * 2 ^ r * ((m - 1).choose (r - 1) : ℤ) := by
  rw [thetaFactor_one_eq, add_comm 1, add_pow]
  rw [map_sum]
  have hterm : ∀ r ∈ Finset.range (p + 1),
      PowerSeries.coeff m ((2 * (PowerSeries.X * oneSubXInv)) ^ r * 1 ^ (p - r) *
        (p.choose r : PowerSeries ℤ)) =
      if 1 ≤ r ∧ r ≤ m then
        (p.choose r : ℤ) * 2 ^ r * ((m - 1).choose (r - 1) : ℤ)
      else 0 := by
    intro r _
    rw [one_pow, mul_one, mul_pow, mul_pow]
    have hre : (2 : PowerSeries ℤ) ^ r * (PowerSeries.X ^ r * oneSubXInv ^ r) *
        (p.choose r : PowerSeries ℤ) =
        PowerSeries.C ((p.choose r : ℤ) * 2 ^ r) * (PowerSeries.X ^ r * oneSubXInv ^ r) := by
      rw [map_mul, map_pow, map_natCast, map_ofNat]
      ring
    rw [hre, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hr0 : r = 0
    · subst hr0
      simp only [pow_zero, PowerSeries.coeff_one]
      have hm0 : m ≠ 0 := by omega
      simp [hm0]
    · by_cases hrm : r ≤ m
      · rw [if_pos hrm, if_pos ⟨by omega, hrm⟩]
        rw [coeff_oneSubXInv_pow r (by omega) (m - r)]
        have harg : r + (m - r) - 1 = m - 1 := by omega
        rw [harg]
        have hsym : (m - 1).choose (m - r) = (m - 1).choose (r - 1) := by
          rw [← Nat.choose_symm (by omega : m - r ≤ m - 1)]
          congr 1; omega
        rw [hsym]
      · rw [if_neg hrm, mul_zero, if_neg (by omega)]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  · intro _ _; rfl

/-- Second explicit formula for `c_p = [X^p] ((1 + X)/(1 - X))^p`. -/
lemma coeff_thetaFactor_one_pow_eq_sum_j (p : ℕ) (hp : 1 ≤ p) :
    PowerSeries.coeff p ((thetaFactor 1) ^ p) =
      ∑ j ∈ Finset.range (p + 1),
        (p.choose j : ℤ) * ((2 * p - j - 1).choose (p - j) : ℤ) := by
  rw [thetaFactor_one_eq_mul, mul_pow, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i ((1 + PowerSeries.X) ^ p) * PowerSeries.coeff j (oneSubXInv ^ p))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have h1 : PowerSeries.coeff j ((1 + PowerSeries.X) ^ p) = (p.choose j : ℤ) := by
    rw [add_comm 1, add_pow, map_sum]
    rw [Finset.sum_eq_single j]
    · simp [PowerSeries.coeff_X_pow]
    · intro b _ hbj
      have hre : PowerSeries.X ^ b * (1 : PowerSeries ℤ) ^ (p - b) * (p.choose b : PowerSeries ℤ) =
          PowerSeries.C (p.choose b : ℤ) * PowerSeries.X ^ b := by
        rw [one_pow, mul_one, map_natCast]; ring
      rw [hre, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hbj.symm, mul_zero]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hj)
  rw [h1, coeff_oneSubXInv_pow p hp (p - j)]
  have harg : p + (p - j) - 1 = 2 * p - j - 1 := by omega
  rw [harg]

/-- In `ZMod p`, `((p - 1).choose k : ZMod p) = (-1)^k` for `k < p`. -/
lemma choose_pred_zmod (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k < p) :
    (((p - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < p := by omega
    have hrec : (k + 1) * (p - 1).choose (k + 1) = (p - 1 - k) * (p - 1).choose k := by
      have := Nat.choose_succ_right_eq (p - 1) k
      linarith
    have hcast : ((k + 1 : ℕ) : ZMod p) * (((p - 1).choose (k + 1) : ℕ) : ZMod p) =
        ((p - 1 - k : ℕ) : ZMod p) * (((p - 1).choose k : ℕ) : ZMod p) := by
      simpa [Nat.cast_mul] using congr_arg (Nat.cast (R := ZMod p)) hrec
    have hsub : ((p - 1 - k : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      have hadd : (p - 1 - k) + (k + 1) = p := by omega
      have h0 : ((p - 1 - k : ℕ) : ZMod p) + ((k + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, hadd, ZMod.natCast_self]
      linear_combination h0
    rw [hsub, ih hk'] at hcast
    have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := Nat.le_of_dvd (Nat.succ_pos k) hdvd
      omega
    have heq : ((k + 1 : ℕ) : ZMod p) * (((p - 1).choose (k + 1) : ℕ) : ZMod p) =
        ((k + 1 : ℕ) : ZMod p) * (-1 : ZMod p) ^ (k + 1) := by
      rw [hcast, pow_succ]; ring
    exact mul_left_cancel₀ hne heq

/-- `p ∣ c_m` for all `1 ≤ m < p`. -/
lemma prime_dvd_c (p m : ℕ) (hp : p.Prime) (hm1 : 1 ≤ m) (hmp : m < p) :
    (p : ℤ) ∣ PowerSeries.coeff m ((thetaFactor 1) ^ p) := by
  rw [coeff_thetaFactor_one_pow_eq_sum_r p m hm1]
  apply Finset.dvd_sum
  intro r hr
  simp only [Finset.mem_Icc] at hr
  have hrp : r < p := by omega
  have hcho : (p : ℤ) ∣ (p.choose r : ℤ) := by
    exact_mod_cast hp.dvd_choose_self (by omega) hrp
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hcho _) _

/-- `p^2 ∣ c_m` for all EVEN `1 ≤ m < p`. -/
lemma prime_sq_dvd_c_even (p m : ℕ) (hp : p.Prime) (hm1 : 1 ≤ m) (hmp : m < p) (heven : Even m) :
    (p : ℤ) ^ 2 ∣ PowerSeries.coeff m ((thetaFactor 1) ^ p) := by
  have : Fact p.Prime := ⟨hp⟩
  -- Show `p^2 ∣ m * c_m` first, then cancel `m` using `gcd(p^2, m) = 1`.
  have hmul_eq : (m : ℤ) * PowerSeries.coeff m ((thetaFactor 1) ^ p) =
      (p : ℤ) * ∑ r ∈ Finset.Icc 1 m,
        ((p - 1).choose (r - 1) : ℤ) * 2 ^ r * (m.choose r : ℤ) := by
    rw [coeff_thetaFactor_one_pow_eq_sum_r p m hm1, min_eq_right (le_of_lt hmp)]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have h1 : m * (m - 1).choose (r - 1) = r * m.choose r := by
      have := Nat.add_one_mul_choose_eq (m - 1) (r - 1)
      have hm' : m - 1 + 1 = m := by omega
      have hr' : r - 1 + 1 = r := by omega
      rw [hm', hr'] at this
      linarith
    have h2 : r * p.choose r = p * (p - 1).choose (r - 1) := by
      have := Nat.add_one_mul_choose_eq (p - 1) (r - 1)
      have hp' : p - 1 + 1 = p := by omega
      have hr' : r - 1 + 1 = r := by omega
      rw [hp', hr'] at this
      linarith
    have h1z : (m : ℤ) * ((m - 1).choose (r - 1) : ℤ) = (r : ℤ) * (m.choose r : ℤ) := by
      exact_mod_cast h1
    have h2z : (r : ℤ) * (p.choose r : ℤ) = (p : ℤ) * ((p - 1).choose (r - 1) : ℤ) := by
      exact_mod_cast h2
    calc (m : ℤ) * ((p.choose r : ℤ) * 2 ^ r * ((m - 1).choose (r - 1) : ℤ))
        = (p.choose r : ℤ) * 2 ^ r * ((m : ℤ) * ((m - 1).choose (r - 1) : ℤ)) := by ring
      _ = (p.choose r : ℤ) * 2 ^ r * ((r : ℤ) * (m.choose r : ℤ)) := by rw [h1z]
      _ = ((r : ℤ) * (p.choose r : ℤ)) * 2 ^ r * (m.choose r : ℤ) := by ring
      _ = ((p : ℤ) * ((p - 1).choose (r - 1) : ℤ)) * 2 ^ r * (m.choose r : ℤ) := by rw [h2z]
      _ = (p : ℤ) * (((p - 1).choose (r - 1) : ℤ) * 2 ^ r * (m.choose r : ℤ)) := by ring
  -- Show the inner sum is divisible by `p`
  have hdvd_sum : (p : ℤ) ∣ ∑ r ∈ Finset.Icc 1 m,
      ((p - 1).choose (r - 1) : ℤ) * 2 ^ r * (m.choose r : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hcast_sum : ∑ r ∈ Finset.Icc 1 m,
        (((p - 1).choose (r - 1) : ℕ) : ZMod p) * (2 : ZMod p) ^ r * ((m.choose r : ℕ) : ZMod p) =
        -(∑ r ∈ Finset.Icc 1 m, (-2 : ZMod p) ^ r * ((m.choose r : ℕ) : ZMod p)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      simp only [Finset.mem_Icc] at hr
      rw [choose_pred_zmod p (r - 1) (by omega)]
      have hpow : (-2 : ZMod p) ^ r = (-1 : ZMod p) ^ r * (2 : ZMod p) ^ r := by
        rw [← mul_pow]; norm_num
      have hneg1 : (-1 : ZMod p) ^ (r - 1) = -((-1 : ZMod p) ^ r) := by
        conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow, hneg1]
      ring
    rw [hcast_sum]
    have hbin : ∑ r ∈ Finset.range (m + 1), (-2 : ZMod p) ^ r * ((m.choose r : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ m := by
      have := add_pow (-2 : ZMod p) (1 : ZMod p) m
      simp only [one_pow, mul_one] at this
      have h21 : (-2 : ZMod p) + 1 = -1 := by ring
      rw [h21] at this
      exact this.symm
    have hsplit : ∑ r ∈ Finset.range (m + 1), (-2 : ZMod p) ^ r * ((m.choose r : ℕ) : ZMod p) =
        1 + ∑ r ∈ Finset.Icc 1 m, (-2 : ZMod p) ^ r * ((m.choose r : ℕ) : ZMod p) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
      · intro j1 _ j2 _ heq; omega
      · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
        exact ⟨j - 1, by omega, by omega⟩
      · intro j _; rfl
    have hev : (-1 : ZMod p) ^ m = 1 := heven.neg_one_pow
    rw [hev] at hbin
    rw [hsplit] at hbin
    have h0 : ∑ r ∈ Finset.Icc 1 m, (-2 : ZMod p) ^ r * ((m.choose r : ℕ) : ZMod p) = 0 := by
      linear_combination hbin
    rw [h0, neg_zero]
  have hp2_mul : (p : ℤ) ^ 2 ∣ (m : ℤ) * PowerSeries.coeff m ((thetaFactor 1) ^ p) := by
    rw [hmul_eq, pow_two]
    exact mul_dvd_mul_left (p : ℤ) hdvd_sum
  have hcop : IsCoprime ((p : ℤ) ^ 2) (m : ℤ) := by
    have hnat : Nat.Coprime (p ^ 2) m :=
      (hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by omega) h; omega)).pow_left 2
    exact_mod_cast hnat.isCoprime
  exact hcop.dvd_of_dvd_mul_left hp2_mul

/-- The `IsGood` invariant on `ℤ[[X]]` modulo `p^3`:
- constant term is `1`
- odd degrees `1 ≤ m < p` are divisible by `p`
- even degrees `2 ≤ m < p` are divisible by `p^2`. -/
def IsGood (p : ℕ) (P : PowerSeries ℤ) : Prop :=
  PowerSeries.coeff 0 P = 1 ∧
  (∀ m, 1 ≤ m → m < p → (p : ℤ) ∣ PowerSeries.coeff m P) ∧
  (∀ m, 1 ≤ m → m < p → Even m → (p : ℤ) ^ 2 ∣ PowerSeries.coeff m P)

lemma isGood_one (p : ℕ) : IsGood p 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · intro m hm _
    have hm0 : m ≠ 0 := by omega
    simp [PowerSeries.coeff_one, hm0]
  · intro m hm _ _
    have hm0 : m ≠ 0 := by omega
    simp [PowerSeries.coeff_one, hm0]

lemma isGood_mul {p : ℕ} {P Q : PowerSeries ℤ} (hP : IsGood p P) (hQ : IsGood p Q) :
    IsGood p (P * Q) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [PowerSeries.coeff_mul, hP.1, hQ.1]
  · intro m hm1 hmp
    rw [PowerSeries.coeff_mul]
    apply Finset.dvd_sum
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : x.1 = 0
    · rw [h1, hP.1, one_mul]
      exact hQ.2.1 x.2 (by omega) (by omega)
    · exact dvd_mul_of_dvd_left (hP.2.1 x.1 (by omega) (by omega)) _
  · intro m hm1 hmp hev
    rw [PowerSeries.coeff_mul]
    apply Finset.dvd_sum
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : x.1 = 0
    · rw [h1, hP.1, one_mul]
      have hx2 : x.2 = m := by omega
      rw [hx2]
      exact hQ.2.2 m hm1 hmp hev
    · by_cases h2 : x.2 = 0
      · rw [h2, hQ.1, mul_one]
        have hx1 : x.1 = m := by omega
        rw [hx1]
        exact hP.2.2 m hm1 hmp hev
      · rw [pow_two]
        exact mul_dvd_mul (hP.2.1 x.1 (by omega) (by omega)) (hQ.2.1 x.2 (by omega) (by omega))

/-- For odd `p`, the `p`-th coefficient of a product of `IsGood` series is additive mod `p^3`! -/
lemma coeff_p_mul_isGood {p : ℕ} (hp_odd : Odd p) {P Q : PowerSeries ℤ}
    (hP : IsGood p P) (hQ : IsGood p Q) :
    PowerSeries.coeff p (P * Q) ≡
      PowerSeries.coeff p P + PowerSeries.coeff p Q [ZMOD (p : ℤ) ^ 3] := by
  rw [Int.modEq_iff_dvd, PowerSeries.coeff_mul]
  have hsplit : ∑ x ∈ Finset.antidiagonal p, PowerSeries.coeff x.1 P * PowerSeries.coeff x.2 Q =
      PowerSeries.coeff p P + PowerSeries.coeff p Q +
        ∑ i ∈ Finset.Ico 1 p, PowerSeries.coeff i P * PowerSeries.coeff (p - i) Q := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i P * PowerSeries.coeff j Q)]
    have hp1 : 1 ≤ p := by rcases hp_odd with ⟨t, rfl⟩; omega
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, hQ.1, mul_one]
    have hmid : ∑ k ∈ Finset.range (p - 1),
        PowerSeries.coeff (k + 1) P * PowerSeries.coeff (p - (k + 1)) Q =
        ∑ i ∈ Finset.Ico 1 p, PowerSeries.coeff i P * PowerSeries.coeff (p - i) Q := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
      · intro k1 _ k2 _ heq; omega
      · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
        exact ⟨i - 1, by omega, by omega⟩
      · intro k _; rfl
    rw [show ∑ k ∈ Finset.range p, PowerSeries.coeff k P * PowerSeries.coeff (p - k) Q =
        PowerSeries.coeff 0 P * PowerSeries.coeff p Q +
          ∑ k ∈ Finset.range (p - 1),
            PowerSeries.coeff (k + 1) P * PowerSeries.coeff (p - (k + 1)) Q by
      rw [show Finset.range p = Finset.range ((p - 1) + 1) by congr 1; omega,
          Finset.sum_range_succ']
      simp [add_comm]]
    simp only [hP.1, one_mul, hmid]
    ring
  rw [hsplit]
  have hsub : PowerSeries.coeff p P + PowerSeries.coeff p Q -
      (PowerSeries.coeff p P + PowerSeries.coeff p Q +
        ∑ i ∈ Finset.Ico 1 p, PowerSeries.coeff i P * PowerSeries.coeff (p - i) Q) =
      -(∑ i ∈ Finset.Ico 1 p, PowerSeries.coeff i P * PowerSeries.coeff (p - i) Q) := by ring
  rw [hsub]
  apply dvd_neg.mpr
  apply Finset.dvd_sum
  intro i hi
  simp only [Finset.mem_Ico] at hi
  rcases Nat.even_or_odd i with hevi | hoddi
  · have h1 := hP.2.2 i hi.1 hi.2 hevi
    have h2 := hQ.2.1 (p - i) (by omega) (by omega)
    have h3 : (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * (p : ℤ) := by ring
    rw [h3]
    exact mul_dvd_mul h1 h2
  · have hev_sub : Even (p - i) := by
      rcases hp_odd with ⟨a, rfl⟩
      rcases hoddi with ⟨b, rfl⟩
      refine ⟨a - b, by omega⟩
    have h1 := hP.2.1 i hi.1 hi.2
    have h2 := hQ.2.2 (p - i) (by omega) (by omega) hev_sub
    have h3 : (p : ℤ) ^ 3 = (p : ℤ) * (p : ℤ) ^ 2 := by ring
    rw [h3]
    exact mul_dvd_mul h1 h2

lemma isGood_thetaFactor_odd_pow (p k : ℕ) (hp : p.Prime) :
    IsGood p ((thetaFactor (2 * k + 1)) ^ p) := by
  have hd : 0 < 2 * k + 1 := by omega
  rw [thetaFactor_eq_expand (2 * k + 1) hd, ← expandPS_pow (2 * k + 1) hd]
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_expandPS, if_pos (dvd_zero _), Nat.zero_div]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [thetaFactor]
  · intro m hm1 hmp
    rw [coeff_expandPS]
    split_ifs with hdvd
    · have hq1 : 1 ≤ m / (2 * k + 1) :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd
      have hqp : m / (2 * k + 1) < p := lt_of_le_of_lt (Nat.div_le_self m _) hmp
      exact prime_dvd_c p (m / (2 * k + 1)) hp hq1 hqp
    · exact dvd_zero _
  · intro m hm1 hmp hev
    rw [coeff_expandPS]
    split_ifs with hdvd
    · have hq1 : 1 ≤ m / (2 * k + 1) :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd
      have hqp : m / (2 * k + 1) < p := lt_of_le_of_lt (Nat.div_le_self m _) hmp
      have hqev : Even (m / (2 * k + 1)) := by
        obtain ⟨q, hq⟩ := hdvd
        have hqeq : m / (2 * k + 1) = q := by rw [hq, Nat.mul_div_cancel_left q hd]
        rw [hqeq]
        rcases hev with ⟨t, ht⟩
        have : (2 * k + 1) * q = 2 * t := by omega
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        rcases hodd with ⟨s, rfl⟩
        have hmod : ((2 * k + 1) * (2 * s + 1)) % 2 = 1 := by simp [Nat.mul_mod]
        omega
      exact prime_sq_dvd_c_even p (m / (2 * k + 1)) hp hq1 hqp hqev
    · exact dvd_zero _

/-- Reduction of `a(p) mod p^3` to `2 * p + c_p mod p^3` for any odd prime `p`. -/
lemma a291697_prime_modEq (p : ℕ) (hp : p.Prime) (hp_odd : Odd p) :
    a291697 p ≡ 2 * (p : ℤ) + PowerSeries.coeff p ((thetaFactor 1) ^ p) [ZMOD (p : ℤ) ^ 3] := by
  have hind : ∀ N : ℕ,
      IsGood p (a291697Prod N p) ∧
      PowerSeries.coeff p (a291697Prod N p) ≡
        ∑ k ∈ Finset.range N, PowerSeries.coeff p ((thetaFactor (2 * k + 1)) ^ p) [ZMOD (p : ℤ) ^ 3] := by
    intro N
    induction N with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa [a291697Prod] using isGood_one p
      · have hp0 : p ≠ 0 := hp.ne_zero
        simp [a291697Prod, PowerSeries.coeff_one, hp0]
    | succ N ih =>
      unfold a291697Prod
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have hfac := isGood_thetaFactor_odd_pow p N hp
      refine ⟨isGood_mul ih.1 hfac, ?_⟩
      exact (coeff_p_mul_isGood hp_odd ih.1 hfac).trans (ih.2.add_right _)
  have hmain := (hind p).2
  unfold a291697
  refine hmain.trans ?_
  -- Evaluate the sum over `k ∈ Finset.range p`: only `k = 0` and `k = (p - 1) / 2` survive!
  have hsum_eq : ∑ k ∈ Finset.range p, PowerSeries.coeff p ((thetaFactor (2 * k + 1)) ^ p) =
      2 * (p : ℤ) + PowerSeries.coeff p ((thetaFactor 1) ^ p) := by
    set k0 := (p - 1) / 2
    have hk0_eq : 2 * k0 + 1 = p := by rcases hp_odd with ⟨t, rfl⟩; omega
    have hk0_lt : k0 < p := by rcases hp_odd with ⟨t, rfl⟩; omega
    have hk0_ne : k0 ≠ 0 := by
      have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, rfl⟩; have := hp.two_le; omega
      omega
    have hpair : ({0, k0} : Finset ℕ) ⊆ Finset.range p := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
      rcases hx with rfl | rfl
      · exact hp.pos
      · exact hk0_lt
    have hzero : ∀ k ∈ Finset.range p, k ∉ ({0, k0} : Finset ℕ) →
        PowerSeries.coeff p ((thetaFactor (2 * k + 1)) ^ p) = 0 := by
      intro k hk hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [thetaFactor_eq_expand (2 * k + 1) (by omega), ← expandPS_pow (2 * k + 1) (by omega),
          coeff_expandPS]
      have hndvd : ¬ (2 * k + 1) ∣ p := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd (2 * k + 1) hdvd with h1 | hp'
        · exact hnot.1 (by omega)
        · exact hnot.2 (by omega)
      simp [hndvd]
    rw [← Finset.sum_subset hpair hzero]
    rw [Finset.sum_pair hk0_ne.symm]
    have hc1 : PowerSeries.coeff p ((thetaFactor (2 * k0 + 1)) ^ p) = 2 * (p : ℤ) := by
      rw [hk0_eq, thetaFactor_eq_expand p hp.pos, ← expandPS_pow p hp.pos, coeff_expandPS,
          if_pos dvd_rfl, Nat.div_self hp.pos]
      rw [coeff_thetaFactor_one_pow_eq_sum_r p 1 le_rfl]
      have hmin : min p 1 = 1 := min_eq_right hp.pos
      rw [hmin]
      simp [Nat.choose_one_right]
      ring
    rw [hc1]
    simp only [mul_zero, zero_add]
    ring
  rw [hsum_eq]

/-! ### 5. Wolstenholme's Theorem: `((2p - 1).choose p : ℤ) ≡ 1 [ZMOD p^3]` for prime `p ≥ 5` -/

private lemma prod_add_eq_factorial_mul_choose (p : ℕ) (hp : 1 ≤ p) :
    (p - 1).factorial * (2 * p - 1).choose (p - 1) = ∏ k ∈ Finset.Ico 1 p, (p + k) := by
  have hprod : p.factorial * ∏ k ∈ Finset.Ico 1 p, (p + k) = (2 * p - 1).factorial := by
    have hgen : ∀ m : ℕ, p.factorial * ∏ k ∈ Finset.Ico 1 (m + 1), (p + k) = (p + m).factorial := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_Ico_succ_top (by omega), ← mul_assoc, ih,
            show p + (m + 1) = (p + m) + 1 by omega, Nat.factorial_succ, mul_comm]
    have h := hgen (p - 1)
    have h1 : p - 1 + 1 = p := by omega
    have h2 : p + (p - 1) = 2 * p - 1 := by omega
    rw [h1, h2] at h
    exact h
  have hch : (2 * p - 1).choose (p - 1) * (p - 1).factorial * p.factorial = (2 * p - 1).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ 2 * p - 1 by omega)
    have hsub : 2 * p - 1 - (p - 1) = p := by omega
    rw [hsub] at this
    exact this
  have hmul : ((p - 1).factorial * (2 * p - 1).choose (p - 1)) * p.factorial =
      (∏ k ∈ Finset.Ico 1 p, (p + k)) * p.factorial := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos p) hmul

lemma wolstenholme (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((2 * p - 1).choose p : ℤ) ≡ 1 [ZMOD (p : ℤ) ^ 3] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hsymm : (2 * p - 1).choose p = (2 * p - 1).choose (p - 1) := by
    rw [← Nat.choose_symm (by omega : p - 1 ≤ 2 * p - 1)]
    congr 1; omega
  rw [hsymm]
  -- Define `f(X) = ∏_{k=1}^{p-1} (X + k) ∈ ℤ[X]`
  let f : Polynomial ℤ := ∏ k ∈ Finset.Ico 1 p, (Polynomial.X + Polynomial.C (k : ℤ))
  -- Step 1: `f.map (ZMod p) = X^(p-1) - 1`
  have hf_mod : f.map (Int.castRingHom (ZMod p)) = Polynomial.X ^ (p - 1) - 1 := by
    let P : Polynomial (ZMod p) := f.map (Int.castRingHom (ZMod p)) - (Polynomial.X ^ (p - 1) - 1)
    suffices hP0 : P = 0 by exact sub_eq_zero.mp hP0
    have hfm : f.map (Int.castRingHom (ZMod p)) =
        ∏ k ∈ Finset.Ico 1 p, (Polynomial.X + Polynomial.C ((k : ℕ) : ZMod p)) := by
      simp [f, Polynomial.map_prod]
    have hf_monic : (f.map (Int.castRingHom (ZMod p))).Monic := by
      rw [hfm]
      exact Polynomial.monic_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_add_C _)
    have hf_deg : (f.map (Int.castRingHom (ZMod p))).natDegree = p - 1 := by
      rw [hfm, Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_add_C _)]
      rw [Finset.sum_congr rfl (fun k _ => Polynomial.natDegree_X_add_C ((k : ℕ) : ZMod p))]
      simp
    have hg_eq : (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - 1 =
        (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - Polynomial.C 1 := by simp
    have hg_monic : ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - 1).Monic := by
      rw [hg_eq]
      exact Polynomial.monic_X_pow_sub_C 1 (by omega)
    have hg_deg : ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - 1).natDegree = p - 1 := by
      rw [hg_eq]
      exact Polynomial.natDegree_X_pow_sub_C (a := (1 : ZMod p))
    -- `P.natDegree < p - 1` because leading terms cancel
    have hP_deg : P = 0 ∨ P.natDegree < p - 1 := by
      by_cases h0 : P = 0
      · exact Or.inl h0
      · right
        have hle : P.natDegree ≤ p - 1 := by
          calc P.natDegree ≤ max (f.map (Int.castRingHom (ZMod p))).natDegree
                ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - 1).natDegree :=
              Polynomial.natDegree_sub_le _ _
            _ = p - 1 := by rw [hf_deg, hg_deg, max_self]
        have hne : P.natDegree ≠ p - 1 := by
          intro heq
          have hcoeff : P.coeff (p - 1) = 0 := by
            have h1 : (f.map (Int.castRingHom (ZMod p))).coeff (p - 1) = 1 := by
              rw [← hf_deg]; exact hf_monic.leadingCoeff
            have h2 : ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - 1).coeff (p - 1) = 1 := by
              have hlc := hg_monic.leadingCoeff
              rw [Polynomial.leadingCoeff, hg_deg] at hlc
              exact hlc
            change (f.map (Int.castRingHom (ZMod p)) - (Polynomial.X ^ (p - 1) - 1)).coeff (p - 1) = 0
            rw [Polynomial.coeff_sub, h1, h2, sub_self]
          have hlc : P.leadingCoeff = 0 := by
            rw [Polynomial.leadingCoeff, heq]; exact hcoeff
          exact h0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
        omega
    rcases hP_deg with h0 | hlt
    · exact h0
    · -- Every nonzero `a : ZMod p` is a root of `P`
      let S : Finset (ZMod p) := Finset.univ.erase 0
      have hScard : S.card = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
      have hroots : ∀ a ∈ S, P.eval a = 0 := by
        intro a ha
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, hfm, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C]
        have hfermat : a ^ (p - 1) - 1 = 0 := by
          rw [ZMod.pow_card_sub_one_eq_one ha0, sub_self]
        rw [hfermat, sub_zero]
        apply Finset.prod_eq_zero (i := (-a).val)
        · rw [Finset.mem_Ico]
          have hna0 : -a ≠ 0 := neg_ne_zero.mpr ha0
          have hpos : 0 < (-a).val := by
            by_contra h
            have : (-a).val = 0 := by omega
            exact hna0 ((ZMod.val_eq_zero (-a)).mp this)
          exact ⟨hpos, ZMod.val_lt (-a)⟩
        · rw [ZMod.natCast_zmod_val, add_neg_cancel]
      exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S hroots (by omega)
  -- Step 2: `p ∣ f.coeff 2`
  have hp_dvd_s2 : (p : ℤ) ∣ f.coeff 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := congr_arg (fun q : Polynomial (ZMod p) => q.coeff 2) hf_mod
    simp only [Polynomial.coeff_map, Int.coe_castRingHom, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_one] at h
    rw [h]
    have hne1 : 2 ≠ p - 1 := by omega
    simp [hne1]
  -- Step 3: `f.eval 0 = (p - 1)!` and `f.eval (-p) = (p - 1)!`
  have hf_deg_int : f.natDegree = p - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_add_C _)]
    rw [Finset.sum_congr rfl (fun (k : ℕ) _ => Polynomial.natDegree_X_add_C (k : ℤ))]
    simp
  have hf_eval_eq : ∀ x : ℤ, f.eval x = ∑ r ∈ Finset.range p, f.coeff r * x ^ r := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (show f.natDegree < p by omega)]
  have hprod_fac : ∏ k ∈ Finset.Ico 1 p, (k : ℤ) = ((p - 1).factorial : ℤ) := by
    have hnat : ∏ k ∈ Finset.Ico 1 p, k = (p - 1).factorial := by
      have hgen : ∀ m, ∏ k ∈ Finset.Ico 1 (m + 1), k = m.factorial := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_Ico_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
      simpa [show p - 1 + 1 = p by omega] using hgen (p - 1)
    simpa [Nat.cast_prod] using congr_arg (Nat.cast (R := ℤ)) hnat
  have hf_zero : f.coeff 0 = ((p - 1).factorial : ℤ) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [f, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, zero_add]
    exact hprod_fac
  have hf_neg_p : f.eval (-(p : ℤ)) = ((p - 1).factorial : ℤ) := by
    simp only [f, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hbij : ∏ k ∈ Finset.Ico 1 p, (-(p : ℤ) + (k : ℤ)) =
        ∏ j ∈ Finset.Ico 1 p, (-(j : ℤ)) := by
      refine Finset.prod_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_Ico] at hk1 hk2; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢
        exact ⟨p - j, by omega, by omega⟩
      · intro k hk; simp only [Finset.mem_Ico] at hk
        rw [Nat.cast_sub (le_of_lt hk.2)]; ring
    rw [hbij, Finset.prod_neg, Nat.card_Ico]
    have hev : Even (p - 1) := by rcases hp_odd with ⟨t, rfl⟩; exact ⟨t, by omega⟩
    rw [hev.neg_one_pow, one_mul]
    exact hprod_fac
  -- Step 4: `p^2 ∣ f.coeff 1` from `f(-p) = f(0)`
  have hp2_dvd_s1 : (p : ℤ) ^ 2 ∣ f.coeff 1 := by
    have heq := hf_eval_eq (-(p : ℤ))
    rw [hf_neg_p] at heq
    have hsplit : ∑ r ∈ Finset.range p, f.coeff r * (-(p : ℤ)) ^ r =
        f.coeff 0 + f.coeff 1 * (-(p : ℤ)) + f.coeff 2 * (-(p : ℤ)) ^ 2 +
          ∑ r ∈ Finset.Ico 3 p, f.coeff r * (-(p : ℤ)) ^ r := by
      have h1 : Finset.range p = Finset.range 3 ∪ Finset.Ico 3 p := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, mul_one, pow_one]
    rw [hsplit, hf_zero] at heq
    have hps1 : (p : ℤ) * f.coeff 1 =
        f.coeff 2 * (p : ℤ) ^ 2 + ∑ r ∈ Finset.Ico 3 p, f.coeff r * (-(p : ℤ)) ^ r := by
      have : (-(p : ℤ)) ^ 2 = (p : ℤ) ^ 2 := by ring
      linarith
    have hp3_dvd : (p : ℤ) ^ 3 ∣ (p : ℤ) * f.coeff 1 := by
      rw [hps1]
      apply dvd_add
      · have h3 : (p : ℤ) ^ 3 = (p : ℤ) * (p : ℤ) ^ 2 := by ring
        rw [h3]
        exact mul_dvd_mul_right hp_dvd_s2 _
      · apply Finset.dvd_sum
        intro r hr
        simp only [Finset.mem_Ico] at hr
        apply dvd_mul_of_dvd_right
        have : (-(p : ℤ)) ^ r = (-1 : ℤ) ^ r * (p : ℤ) ^ r := by rw [← mul_pow]; ring
        rw [this]
        exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hr.1) _
    have hp3_eq : (p : ℤ) ^ 3 = (p : ℤ) * (p : ℤ) ^ 2 := by ring
    rw [hp3_eq] at hp3_dvd
    exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp hp3_dvd
  -- Step 5: `p^3 ∣ f(p) - (p - 1)!`
  have hf_p : f.eval (p : ℤ) = ((p - 1).factorial : ℤ) * ((2 * p - 1).choose (p - 1) : ℤ) := by
    simp only [f, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact_mod_cast (prod_add_eq_factorial_mul_choose p hp.pos).symm
  have hp3_dvd_diff : (p : ℤ) ^ 3 ∣ f.eval (p : ℤ) - ((p - 1).factorial : ℤ) := by
    rw [hf_eval_eq (p : ℤ)]
    have hsplit : ∑ r ∈ Finset.range p, f.coeff r * (p : ℤ) ^ r =
        f.coeff 0 + f.coeff 1 * (p : ℤ) + f.coeff 2 * (p : ℤ) ^ 2 +
          ∑ r ∈ Finset.Ico 3 p, f.coeff r * (p : ℤ) ^ r := by
      have h1 : Finset.range p = Finset.range 3 ∪ Finset.Ico 3 p := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, mul_one, pow_one]
    rw [hsplit, hf_zero]
    have hre : ((p - 1).factorial : ℤ) + f.coeff 1 * (p : ℤ) + f.coeff 2 * (p : ℤ) ^ 2 +
        (∑ r ∈ Finset.Ico 3 p, f.coeff r * (p : ℤ) ^ r) - ((p - 1).factorial : ℤ) =
        f.coeff 1 * (p : ℤ) + f.coeff 2 * (p : ℤ) ^ 2 +
          ∑ r ∈ Finset.Ico 3 p, f.coeff r * (p : ℤ) ^ r := by ring
    rw [hre]
    apply dvd_add
    · apply dvd_add
      · have h3 : (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * (p : ℤ) := by ring
        rw [h3]; exact mul_dvd_mul_right hp2_dvd_s1 _
      · have h3 : (p : ℤ) ^ 3 = (p : ℤ) * (p : ℤ) ^ 2 := by ring
        rw [h3]; exact mul_dvd_mul_right hp_dvd_s2 _
    · apply Finset.dvd_sum
      intro r hr
      simp only [Finset.mem_Ico] at hr
      exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hr.1) _
  -- Step 6: Cancel `(p - 1)!` using `gcd(p^3, (p - 1)!) = 1`
  rw [hf_p] at hp3_dvd_diff
  have hfac_diff : ((p - 1).factorial : ℤ) * ((2 * p - 1).choose (p - 1) : ℤ) -
      ((p - 1).factorial : ℤ) =
      ((p - 1).factorial : ℤ) * (((2 * p - 1).choose (p - 1) : ℤ) - 1) := by ring
  rw [hfac_diff] at hp3_dvd_diff
  have hcop : IsCoprime ((p : ℤ) ^ 3) ((p - 1).factorial : ℤ) := by
    have hnat : Nat.Coprime (p ^ 3) (p - 1).factorial :=
      (hp.coprime_iff_not_dvd.mpr (by
        intro h
        have := hp.dvd_factorial.mp h
        omega)).pow_left 3
    exact_mod_cast hnat.isCoprime
  have hdvd_fin := hcop.dvd_of_dvd_mul_left hp3_dvd_diff
  rw [Int.modEq_iff_dvd]
  have : 1 - ((2 * p - 1).choose (p - 1) : ℤ) = -(((2 * p - 1).choose (p - 1) : ℤ) - 1) := by ring
  rw [this]
  exact dvd_neg.mpr hdvd_fin

/-! ### 6. Middle sum vanishes modulo `p^3` for all odd primes `p` -/

lemma middle_sum_dvd_prime_cube (p : ℕ) (hp : p.Prime) (hp_odd : Odd p) :
    (p : ℤ) ^ 3 ∣ ∑ j ∈ Finset.Ico 1 p, (p.choose j : ℤ) * ((2 * p - j - 1).choose (p - j) : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  -- For `1 ≤ j < p`, define `A j = p.choose j / p` and `B j = (2p - j - 1).choose (p - j) / p`.
  have hA_dvd : ∀ j ∈ Finset.Ico 1 p, p ∣ p.choose j := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact hp.dvd_choose_self (by omega) hj.2
  have hB_dvd : ∀ j ∈ Finset.Ico 1 p, p ∣ (2 * p - j - 1).choose (p - j) := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    have hfac : (2 * p - j - 1).choose (p - j) * (p - j).factorial * (p - 1).factorial =
        (2 * p - j - 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show p - j ≤ 2 * p - j - 1 by omega)
      have hsub : 2 * p - j - 1 - (p - j) = p - 1 := by omega
      rw [hsub] at this
      exact this
    have hp_dvd_num : p ∣ (2 * p - j - 1).factorial :=
      hp.dvd_factorial.mpr (by omega)
    rw [← hfac] at hp_dvd_num
    have hnd1 : ¬ p ∣ (p - 1).factorial := fun h => by have := hp.dvd_factorial.mp h; omega
    have hnd2 : ¬ p ∣ (p - j).factorial := fun h => by have := hp.dvd_factorial.mp h; omega
    rcases hp.dvd_mul.mp hp_dvd_num with h12 | h3
    · rcases hp.dvd_mul.mp h12 with h1 | h2
      · exact h1
      · exact absurd h2 hnd2
    · exact absurd h3 hnd1
  -- Rewrite the sum as `p^2 * ∑ A_j * B_j`
  have hsum_fac : ∑ j ∈ Finset.Ico 1 p, (p.choose j : ℤ) * ((2 * p - j - 1).choose (p - j) : ℤ) =
      (p : ℤ) ^ 2 * ∑ j ∈ Finset.Ico 1 p,
        ((p.choose j / p : ℕ) : ℤ) * (((2 * p - j - 1).choose (p - j) / p : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have h1 : p * (p.choose j / p) = p.choose j := Nat.mul_div_cancel' (hA_dvd j hj)
    have h2 : p * ((2 * p - j - 1).choose (p - j) / p) = (2 * p - j - 1).choose (p - j) :=
      Nat.mul_div_cancel' (hB_dvd j hj)
    have h1z : (p.choose j : ℤ) = (p : ℤ) * ((p.choose j / p : ℕ) : ℤ) := by exact_mod_cast h1.symm
    have h2z : ((2 * p - j - 1).choose (p - j) : ℤ) =
        (p : ℤ) * (((2 * p - j - 1).choose (p - j) / p : ℕ) : ℤ) := by exact_mod_cast h2.symm
    rw [h1z, h2z]; ring
  rw [hsum_fac, show (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * (p : ℤ) by ring]
  apply mul_dvd_mul_left
  -- Show `∑ (A_j * B_j : ZMod p) = 0`
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  have hterm_zmod : ∀ j ∈ Finset.Ico 1 p,
      ((p.choose j / p : ℕ) : ZMod p) * (((2 * p - j - 1).choose (p - j) / p : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ j * ((j : ZMod p)⁻¹) ^ 2 := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hjne : (j : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
    -- Compute `A_j mod p`
    have hA_eq : ((p.choose j / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹ := by
      have hnat : j * (p.choose j / p) = (p - 1).choose (j - 1) := by
        have h1 : j * p.choose j = p * (p - 1).choose (j - 1) := by
          have := Nat.add_one_mul_choose_eq (p - 1) (j - 1)
          rw [show p - 1 + 1 = p by omega, show j - 1 + 1 = j by omega] at this
          linarith
        have h2 : p * (j * (p.choose j / p)) = p * (p - 1).choose (j - 1) := by
          calc p * (j * (p.choose j / p)) = j * (p * (p.choose j / p)) := by ring
            _ = j * p.choose j := by rw [Nat.mul_div_cancel' (hA_dvd j (Finset.mem_Ico.mpr hj))]
            _ = p * (p - 1).choose (j - 1) := h1
        exact Nat.eq_of_mul_eq_mul_left hp.pos h2
      have hcast : (j : ZMod p) * ((p.choose j / p : ℕ) : ZMod p) =
          (((p - 1).choose (j - 1) : ℕ) : ZMod p) := by
        simpa [Nat.cast_mul] using congr_arg (Nat.cast (R := ZMod p)) hnat
      rw [choose_pred_zmod p (j - 1) (by omega)] at hcast
      calc ((p.choose j / p : ℕ) : ZMod p)
          = (j : ZMod p)⁻¹ * ((j : ZMod p) * ((p.choose j / p : ℕ) : ZMod p)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hjne, one_mul]
        _ = (j : ZMod p)⁻¹ * (-1 : ZMod p) ^ (j - 1) := by rw [hcast]
        _ = (-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹ := mul_comm _ _
    -- Compute `B_j mod p`
    have hB_eq : (((2 * p - j - 1).choose (p - j) / p : ℕ) : ZMod p) = -((j : ZMod p)⁻¹) := by
      have hprod_eq : (p - j).factorial * ((2 * p - j - 1).choose (p - j) / p) =
          ∏ i ∈ Finset.Ico 1 (p - j), (p + i) := by
        have hgen : ∀ m, p.factorial * ∏ i ∈ Finset.Ico 1 (m + 1), (p + i) = (p + m).factorial := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.prod_Ico_succ_top (by omega), ← mul_assoc, ih,
                show p + (m + 1) = (p + m) + 1 by omega, Nat.factorial_succ, mul_comm]
        have h1 := hgen (p - j - 1)
        have hm1 : p - j - 1 + 1 = p - j := by omega
        have hm2 : p + (p - j - 1) = 2 * p - j - 1 := by omega
        rw [hm1, hm2] at h1
        have hch : (2 * p - j - 1).choose (p - j) * (p - j).factorial * (p - 1).factorial =
            (2 * p - j - 1).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show p - j ≤ 2 * p - j - 1 by omega)
          rw [show 2 * p - j - 1 - (p - j) = p - 1 by omega] at this
          exact this
        have hpf : p.factorial = p * (p - 1).factorial := by
          have h := Nat.factorial_succ (p - 1)
          rw [show p - 1 + 1 = p by omega] at h
          exact h
        rw [hpf, mul_assoc] at h1
        have h2 : p * ((p - j).factorial * ((2 * p - j - 1).choose (p - j) / p)) * (p - 1).factorial =
            p * (∏ i ∈ Finset.Ico 1 (p - j), (p + i)) * (p - 1).factorial := by
          have hmul : p * ((2 * p - j - 1).choose (p - j) / p) = (2 * p - j - 1).choose (p - j) :=
            Nat.mul_div_cancel' (hB_dvd j (Finset.mem_Ico.mpr hj))
          calc p * ((p - j).factorial * ((2 * p - j - 1).choose (p - j) / p)) * (p - 1).factorial
              = (p * ((2 * p - j - 1).choose (p - j) / p)) * (p - j).factorial * (p - 1).factorial := by ring
            _ = (2 * p - j - 1).choose (p - j) * (p - j).factorial * (p - 1).factorial := by rw [hmul]
            _ = (2 * p - j - 1).factorial := hch
            _ = p * ((p - 1).factorial * ∏ i ∈ Finset.Ico 1 (p - j), (p + i)) := h1.symm
            _ = p * (∏ i ∈ Finset.Ico 1 (p - j), (p + i)) * (p - 1).factorial := by ring
        have h3 := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (p - 1)) h2
        exact Nat.eq_of_mul_eq_mul_left hp.pos h3
      have hcast : (((p - j).factorial : ℕ) : ZMod p) *
          (((2 * p - j - 1).choose (p - j) / p : ℕ) : ZMod p) =
          ∏ i ∈ Finset.Ico 1 (p - j), (((p + i : ℕ) : ZMod p)) := by
        have := congr_arg (Nat.cast (R := ZMod p)) hprod_eq
        simpa [Nat.cast_prod] using this
      have hprod_mod : ∏ i ∈ Finset.Ico 1 (p - j), (((p + i : ℕ) : ZMod p)) =
          (((p - j - 1).factorial : ℕ) : ZMod p) := by
        have h1 : ∏ i ∈ Finset.Ico 1 (p - j), (((p + i : ℕ) : ZMod p)) =
            ∏ i ∈ Finset.Ico 1 (p - j), (i : ZMod p) := by
          apply Finset.prod_congr rfl
          intro i _
          push_cast
          simp
        rw [h1]
        have hnat : ∏ i ∈ Finset.Ico 1 (p - j), i = (p - j - 1).factorial := by
          have hgen : ∀ m, ∏ i ∈ Finset.Ico 1 (m + 1), i = m.factorial := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.prod_Ico_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
          simpa [show p - j - 1 + 1 = p - j by omega] using hgen (p - j - 1)
        simpa [Nat.cast_prod] using congr_arg (Nat.cast (R := ZMod p)) hnat
      rw [hprod_mod] at hcast
      have hfac_split : (p - j).factorial = (p - j) * (p - j - 1).factorial := by
        have h := Nat.factorial_succ (p - j - 1)
        rw [show p - j - 1 + 1 = p - j by omega] at h
        exact h
      rw [hfac_split, Nat.cast_mul, mul_comm ((p - j : ℕ) : ZMod p), mul_assoc] at hcast
      have hne_fac : (((p - j - 1).factorial : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h; have := hp.dvd_factorial.mp h; omega
      have hcancel : ((p - j : ℕ) : ZMod p) *
          (((2 * p - j - 1).choose (p - j) / p : ℕ) : ZMod p) = 1 := by
        apply mul_left_cancel₀ hne_fac
        rw [mul_one]
        exact hcast
      have hsub_zmod : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
        have hadd : (p - j) + j = p := by omega
        have h0 : (((p - j) + j : ℕ) : ZMod p) = 0 := by rw [hadd, ZMod.natCast_self]
        push_cast at h0
        linear_combination h0
      rw [hsub_zmod] at hcancel
      calc (((2 * p - j - 1).choose (p - j) / p : ℕ) : ZMod p)
          = -((j : ZMod p)⁻¹) * (-(j : ZMod p) *
              (((2 * p - j - 1).choose (p - j) / p : ℕ) : ZMod p)) := by
            rw [← mul_assoc]; simp [inv_mul_cancel₀ hjne]
        _ = -((j : ZMod p)⁻¹) * 1 := by rw [hcancel]
        _ = -((j : ZMod p)⁻¹) := mul_one _
    rw [hA_eq, hB_eq]
    have hneg1 : (-1 : ZMod p) ^ (j - 1) * (-1 : ZMod p) = (-1 : ZMod p) ^ j := by
      conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    calc (-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹ * -(j : ZMod p)⁻¹
        = ((-1 : ZMod p) ^ (j - 1) * (-1 : ZMod p)) * ((j : ZMod p)⁻¹) ^ 2 := by ring
      _ = (-1 : ZMod p) ^ j * ((j : ZMod p)⁻¹) ^ 2 := by rw [hneg1]
  rw [Finset.sum_congr rfl hterm_zmod]
  -- Pair `j ↦ p - j`: `S = -S` in `ZMod p` (with `p` odd), hence `S = 0`!
  set S : ZMod p := ∑ j ∈ Finset.Ico 1 p, (-1 : ZMod p) ^ j * ((j : ZMod p)⁻¹) ^ 2
  have hS_eq : S = -S := by
    simp only [S, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj ⊢
      exact ⟨p - j, by omega, by omega⟩
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      have hsub : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
        have hadd : (p - j) + j = p := by omega
        have h0 : (((p - j) + j : ℕ) : ZMod p) = 0 := by rw [hadd, ZMod.natCast_self]
        push_cast at h0
        linear_combination h0
      have hpow : (-1 : ZMod p) ^ (p - j) = -((-1 : ZMod p) ^ j) := by
        have hsum_odd : Odd ((p - j) + j) := by rw [Nat.sub_add_cancel (le_of_lt hj.2)]; exact hp_odd
        have hmul : (-1 : ZMod p) ^ (p - j) * (-1 : ZMod p) ^ j = -1 := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hj.2)]
          exact hp_odd.neg_one_pow
        have hsq : (-1 : ZMod p) ^ j * (-1 : ZMod p) ^ j = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ZMod p) ^ (p - j)
            = (-1 : ZMod p) ^ (p - j) * ((-1 : ZMod p) ^ j * (-1 : ZMod p) ^ j) := by
              rw [hsq, mul_one]
          _ = ((-1 : ZMod p) ^ (p - j) * (-1 : ZMod p) ^ j) * (-1 : ZMod p) ^ j := by ring
          _ = -((-1 : ZMod p) ^ j) := by rw [hmul]; ring
      rw [hsub, hpow, inv_neg, neg_sq]
      ring
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [Ne, ← Nat.cast_two, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    rcases hp_odd with ⟨t, rfl⟩
    have := hp.two_le
    omega
  have h2S : (2 : ZMod p) * S = 0 := by linear_combination hS_eq
  exact (mul_eq_zero.mp h2S).resolve_left h2ne

/-! ### 7. Main Supercongruence Theorem -/

/-- **Peter Bala's Supercongruence Conjecture for OEIS A291697 (April 18, 2023):**
For every prime `p ≥ 5`, `a(p) ≡ 2 * p + 2 [ZMOD p^3]`. -/
theorem bala_supercongruence (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    a291697 p ≡ 2 * (p : ℤ) + 2 [ZMOD (p : ℤ) ^ 3] := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h1 := a291697_prime_modEq p hp hp_odd
  have hcp : PowerSeries.coeff p ((thetaFactor 1) ^ p) ≡ 2 [ZMOD (p : ℤ) ^ 3] := by
    rw [coeff_thetaFactor_one_pow_eq_sum_j p hp.pos]
    have hsplit : ∑ j ∈ Finset.range (p + 1),
        (p.choose j : ℤ) * ((2 * p - j - 1).choose (p - j) : ℤ) =
        ((2 * p - 1).choose p : ℤ) + 1 +
          ∑ j ∈ Finset.Ico 1 p, (p.choose j : ℤ) * ((2 * p - j - 1).choose (p - j) : ℤ) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hmid : ∑ k ∈ Finset.range (p - 1),
          (p.choose (k + 1) : ℤ) * ((2 * p - (k + 1) - 1).choose (p - (k + 1)) : ℤ) =
          ∑ j ∈ Finset.Ico 1 p, (p.choose j : ℤ) * ((2 * p - j - 1).choose (p - j) : ℤ) := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
        · intro k1 _ k2 _ heq; omega
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
          exact ⟨j - 1, by omega, by omega⟩
        · intro k _; rfl
      rw [show ∑ k ∈ Finset.range p,
          (p.choose k : ℤ) * ((2 * p - k - 1).choose (p - k) : ℤ) =
          ((2 * p - 1).choose p : ℤ) +
            ∑ k ∈ Finset.range (p - 1),
              (p.choose (k + 1) : ℤ) * ((2 * p - (k + 1) - 1).choose (p - (k + 1)) : ℤ) by
        rw [show Finset.range p = Finset.range ((p - 1) + 1) by congr 1; omega,
            Finset.sum_range_succ']
        simp [add_comm]]
      rw [hmid]
      ring
    rw [hsplit]
    have hwol := wolstenholme p hp hp5
    have hmid0 : (∑ j ∈ Finset.Ico 1 p, (p.choose j : ℤ) * ((2 * p - j - 1).choose (p - j) : ℤ)) ≡
        0 [ZMOD (p : ℤ) ^ 3] := by
      rw [Int.modEq_zero_iff_dvd]
      exact middle_sum_dvd_prime_cube p hp hp_odd
    have hcomb := (hwol.add_right (1 : ℤ)).add hmid0
    simpa using hcomb
  exact h1.trans (hcp.add_left (2 * (p : ℤ)))

end OEIS_A291697

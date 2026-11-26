import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# OEIS A211417: Peter Bala's August 2025 Divisibility Conjectures

We consider Vasyunin's sporadic integral factorial ratio sequence (OEIS A211417):
  `a(n) = (30n)! * n! / ((15n)! * (10n)! * (6n)!)`

We formally prove:
1. Vasyunin's integrality theorem:
   `(15*n)! * (10*n)! * (6*n)! ∣ (30*n)! * n!` for all `n : ℕ`.
2. Peter Bala's four divisibility conjectures (August 2025):
   - `(2 * n + 1) ∣ 7 * a(n)`
   - `(3 * n + 1) ∣ a(n)`
   - `(5 * n + 1) ∣ a(n)`
   - `(2 * n + 1) * (3 * n + 1) * (5 * n + 1) ∣ 42 * a(n)`
-/

namespace OEIS_A211417

open Finset

def a211417Num (n : ℕ) : ℕ :=
  (30 * n).factorial * n.factorial

def a211417Den (n : ℕ) : ℕ :=
  (15 * n).factorial * (10 * n).factorial * (6 * n).factorial

def a211417 (n : ℕ) : ℕ :=
  a211417Num n / a211417Den n

lemma a211417Num_pos (n : ℕ) : 0 < a211417Num n := by
  unfold a211417Num
  positivity

lemma a211417Den_pos (n : ℕ) : 0 < a211417Den n := by
  unfold a211417Den
  positivity

/-- The step function appearing in Legendre's formula for `v_p(a(n))`. -/
def fStep (n d : ℕ) : ℕ :=
  (30 * n) / d + n / d - ((15 * n) / d + (10 * n) / d + (6 * n) / d)

private lemma mul_div_eq_mul_div_add_mul_mod_div (c n d : ℕ) (hd : 0 < d) :
    (c * n) / d = c * (n / d) + (c * (n % d)) / d := by
  have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
  conv_lhs => rw [hdiv, mul_add, ← mul_assoc, mul_comm c d, mul_assoc]
  rw [Nat.mul_add_div hd]

private lemma div_factor_eq (a b r d : ℕ) (ha : 0 < a) :
    (b * r) / d = (a * b * r) / d / a := by
  rw [Nat.div_div_eq_div_mul]
  have h : a * b * r = b * r * a := by ring
  rw [h, Nat.mul_div_mul_right _ _ ha]

lemma fStep_sum_le (n d : ℕ) (hd : 0 < d) :
    (15 * n) / d + (10 * n) / d + (6 * n) / d ≤ (30 * n) / d + n / d := by
  rw [mul_div_eq_mul_div_add_mul_mod_div 15 n d hd,
      mul_div_eq_mul_div_add_mul_mod_div 10 n d hd,
      mul_div_eq_mul_div_add_mul_mod_div 6 n d hd,
      mul_div_eq_mul_div_add_mul_mod_div 30 n d hd]
  set r := n % d
  set t := (30 * r) / d
  have hr : r < d := Nat.mod_lt n hd
  have ht : t < 30 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    omega
  have h15 : (15 * r) / d = t / 2 := div_factor_eq 2 15 r d (by decide)
  have h10 : (10 * r) / d = t / 3 := div_factor_eq 3 10 r d (by decide)
  have h6 : (6 * r) / d = t / 5 := div_factor_eq 5 6 r d (by decide)
  rw [h15, h10, h6]
  omega

lemma fStep_eq_t (n d : ℕ) (hd : 0 < d) :
    fStep n d =
      (30 * (n % d)) / d -
        ((30 * (n % d)) / d / 2 + (30 * (n % d)) / d / 3 + (30 * (n % d)) / d / 5) := by
  unfold fStep
  rw [mul_div_eq_mul_div_add_mul_mod_div 15 n d hd,
      mul_div_eq_mul_div_add_mul_mod_div 10 n d hd,
      mul_div_eq_mul_div_add_mul_mod_div 6 n d hd,
      mul_div_eq_mul_div_add_mul_mod_div 30 n d hd]
  set r := n % d
  set t := (30 * r) / d
  have h15 : (15 * r) / d = t / 2 := div_factor_eq 2 15 r d (by decide)
  have h10 : (10 * r) / d = t / 3 := div_factor_eq 3 10 r d (by decide)
  have h6 : (6 * r) / d = t / 5 := div_factor_eq 5 6 r d (by decide)
  rw [h15, h10, h6]
  omega

lemma fStep_eq_one_of_range (n d : ℕ) (h1 : 5 * n < d) (h2 : d ≤ 30 * n) :
    fStep n d = 1 := by
  have hd : 0 < d := by omega
  rw [fStep_eq_t n d hd]
  have hmod : n % d = n := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  have ht1 : 1 ≤ (30 * n) / d := by
    rw [Nat.le_div_iff_mul_le hd]; omega
  have ht2 : (30 * n) / d < 6 := by
    rw [Nat.div_lt_iff_lt_mul hd]; omega
  omega

private lemma dvd_mul_mod_add_one {c n d : ℕ} (hdvd : d ∣ c * n + 1) :
    d ∣ c * (n % d) + 1 := by
  have h := Nat.div_add_mod n d
  obtain ⟨m, hm⟩ := hdvd
  have hlin : d * m = d * (c * (n / d)) + (c * (n % d) + 1) := by
    have : c * (d * (n / d) + n % d) = c * n := congr_arg (c * ·) h
    linarith
  by_cases hd0 : d = 0
  · subst hd0; omega
  have hle : c * (n / d) ≤ m :=
    Nat.le_of_mul_le_mul_left (by omega : d * (c * (n / d)) ≤ d * m) (Nat.pos_of_ne_zero hd0)
  refine ⟨m - c * (n / d), ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

lemma fStep_eq_one_of_dvd_two_mul_add_one (n d : ℕ) (hd : 8 ≤ d) (hdvd : d ∣ 2 * n + 1) :
    fStep n d = 1 := by
  have hdpos : 0 < d := by omega
  rw [fStep_eq_t n d hdpos]
  set r := n % d
  have hr : r < d := Nat.mod_lt n hdpos
  have hr_dvd : d ∣ 2 * r + 1 := dvd_mul_mod_add_one hdvd
  obtain ⟨k, hk⟩ := hr_dvd
  have hk1 : k = 1 := by
    by_contra hne
    have : k = 0 ∨ k ≥ 2 := by omega
    rcases this with rfl | h2 <;> nlinarith
  subst hk1
  have h30r : 30 * r = 15 * d - 15 := by omega
  rw [h30r]
  have ht1 : 13 ≤ (15 * d - 15) / d := by
    rw [Nat.le_div_iff_mul_le hdpos]; omega
  have ht2 : (15 * d - 15) / d < 15 := by
    rw [Nat.div_lt_iff_lt_mul hdpos]; omega
  omega

lemma fStep_eq_one_of_dvd_three_mul_add_one (n d : ℕ)
    (hd : d = 4 ∨ d = 7 ∨ 10 ≤ d) (hdvd : d ∣ 3 * n + 1) :
    fStep n d = 1 := by
  have hdpos : 0 < d := by omega
  rw [fStep_eq_t n d hdpos]
  set r := n % d
  have hr : r < d := Nat.mod_lt n hdpos
  have hr_dvd : d ∣ 3 * r + 1 := dvd_mul_mod_add_one hdvd
  obtain ⟨k, hk⟩ := hr_dvd
  have hk12 : k = 1 ∨ k = 2 := by
    by_contra hne
    have : k = 0 ∨ k ≥ 3 := by omega
    rcases this with rfl | h3 <;> nlinarith
  rcases hk12 with rfl | rfl
  · have h30r : 30 * r = 10 * d - 10 := by omega
    rw [h30r]
    have ht1 : 7 ≤ (10 * d - 10) / d := by
      rw [Nat.le_div_iff_mul_le hdpos]; omega
    have ht2 : (10 * d - 10) / d < 10 := by
      rw [Nat.div_lt_iff_lt_mul hdpos]; omega
    omega
  · have hd10 : 10 ≤ d := by
      rcases hd with rfl | rfl | h10 <;> omega
    have h30r : 30 * r = 20 * d - 10 := by omega
    rw [h30r]
    have ht1 : 19 ≤ (20 * d - 10) / d := by
      rw [Nat.le_div_iff_mul_le hdpos]; omega
    have ht2 : (20 * d - 10) / d < 20 := by
      rw [Nat.div_lt_iff_lt_mul hdpos]; omega
    omega

lemma fStep_eq_one_of_dvd_five_mul_add_one (n d : ℕ) (hd : 6 ≤ d) (hdvd : d ∣ 5 * n + 1) :
    fStep n d = 1 := by
  have hdpos : 0 < d := by omega
  rw [fStep_eq_t n d hdpos]
  set r := n % d
  have hr : r < d := Nat.mod_lt n hdpos
  have hr_dvd : d ∣ 5 * r + 1 := dvd_mul_mod_add_one hdvd
  obtain ⟨k, hk⟩ := hr_dvd
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
    by_contra hne
    have : k = 0 ∨ k ≥ 5 := by omega
    rcases this with rfl | h5 <;> nlinarith
  rcases hk_cases with rfl | rfl | rfl | rfl
  · have h30r : 30 * r = 6 * d - 6 := by omega
    rw [h30r]
    have ht1 : 5 ≤ (6 * d - 6) / d := by rw [Nat.le_div_iff_mul_le hdpos]; omega
    have ht2 : (6 * d - 6) / d < 6 := by rw [Nat.div_lt_iff_lt_mul hdpos]; omega
    omega
  · have h30r : 30 * r = 12 * d - 6 := by omega
    rw [h30r]
    have ht1 : 11 ≤ (12 * d - 6) / d := by rw [Nat.le_div_iff_mul_le hdpos]; omega
    have ht2 : (12 * d - 6) / d < 12 := by rw [Nat.div_lt_iff_lt_mul hdpos]; omega
    omega
  · have h30r : 30 * r = 18 * d - 6 := by omega
    rw [h30r]
    have ht1 : 17 ≤ (18 * d - 6) / d := by rw [Nat.le_div_iff_mul_le hdpos]; omega
    have ht2 : (18 * d - 6) / d < 18 := by rw [Nat.div_lt_iff_lt_mul hdpos]; omega
    omega
  · have h30r : 30 * r = 24 * d - 6 := by omega
    rw [h30r]
    have ht1 : 23 ≤ (24 * d - 6) / d := by rw [Nat.le_div_iff_mul_le hdpos]; omega
    have ht2 : (24 * d - 6) / d < 24 := by rw [Nat.div_lt_iff_lt_mul hdpos]; omega
    omega

/-! ### Legendre's formula and Vasyunin's integrality theorem -/

private lemma lt_prime_pow_bound (p : ℕ) (hp : p.Prime) (m : ℕ) :
    m < p ^ (m + 1) := by
  calc m < 2 ^ m := Nat.lt_two_pow_self
    _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
    _ ≤ p ^ (m + 1) := Nat.pow_le_pow_left hp.two_le _

private lemma log_lt_of_lt_pow' {p m B : ℕ} (hB_pos : 0 < B) (hm : m < p ^ B) :
    Nat.log p m < B := by
  by_cases hm0 : m = 0
  · subst hm0; simpa using hB_pos
  · exact Nat.log_lt_of_lt_pow hm0 hm

lemma multiplicity_a211417Num (p : ℕ) [Fact p.Prime] (n B : ℕ) (hB_pos : 0 < B)
    (hB : 30 * n < p ^ B) :
    multiplicity p (a211417Num n) = ∑ k ∈ Finset.Ico 1 B, ((30 * n) / p ^ k + n / p ^ k) := by
  unfold a211417Num
  rw [Nat.multiplicity_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  rw [multiplicity_factorial (log_lt_of_lt_pow' hB_pos hB),
      multiplicity_factorial (log_lt_of_lt_pow' hB_pos (by omega : n < p ^ B))]
  rw [Finset.sum_add_distrib]

lemma multiplicity_a211417Den (p : ℕ) [Fact p.Prime] (n B : ℕ) (hB_pos : 0 < B)
    (hB : 30 * n < p ^ B) :
    multiplicity p (a211417Den n) =
      ∑ k ∈ Finset.Ico 1 B, ((15 * n) / p ^ k + (10 * n) / p ^ k + (6 * n) / p ^ k) := by
  unfold a211417Den
  rw [Nat.multiplicity_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      Nat.multiplicity_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  rw [multiplicity_factorial (log_lt_of_lt_pow' hB_pos (by omega : 15 * n < p ^ B)),
      multiplicity_factorial (log_lt_of_lt_pow' hB_pos (by omega : 10 * n < p ^ B)),
      multiplicity_factorial (log_lt_of_lt_pow' hB_pos (by omega : 6 * n < p ^ B))]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

lemma multiplicity_a211417Den_le_Num (p : ℕ) [Fact p.Prime] (n : ℕ) :
    multiplicity p (a211417Den n) ≤ multiplicity p (a211417Num n) := by
  set B := 30 * n + 1
  have hB : 30 * n < p ^ B := lt_prime_pow_bound p Fact.out (30 * n)
  rw [multiplicity_a211417Den p n B (by omega) hB, multiplicity_a211417Num p n B (by omega) hB]
  apply Finset.sum_le_sum
  intro k _
  exact fStep_sum_le n (p ^ k) (pow_pos (Fact.out : p.Prime).pos k)

/-- **Vasyunin's Integrality Theorem (OEIS A211417):**
`(15n)! (10n)! (6n)!` divides `(30n)! n!` for all `n : ℕ`. -/
theorem a211417_dvd (n : ℕ) : a211417Den n ∣ a211417Num n := by
  rw [← Nat.factorization_le_iff_dvd (a211417Den_pos n).ne' (a211417Num_pos n).ne']
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    exact multiplicity_a211417Den_le_Num p n
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma a211417_mul_den (n : ℕ) : a211417 n * a211417Den n = a211417Num n :=
  Nat.div_mul_cancel (a211417_dvd n)

lemma a211417_pos (n : ℕ) : 0 < a211417 n := by
  have h := a211417_mul_den n
  have hnum := a211417Num_pos n
  by_contra h0
  push Not at h0
  have : a211417 n = 0 := Nat.eq_zero_of_le_zero h0
  rw [this, zero_mul] at h
  omega

lemma multiplicity_a211417 (p : ℕ) [Fact p.Prime] (n B : ℕ) (hB_pos : 0 < B)
    (hB : 30 * n < p ^ B) :
    multiplicity p (a211417 n) = ∑ k ∈ Finset.Ico 1 B, fStep n (p ^ k) := by
  have hmul : multiplicity p (a211417 n) + multiplicity p (a211417Den n) =
      multiplicity p (a211417Num n) := by
    rw [← Nat.multiplicity_mul (a211417_pos n).ne' (a211417Den_pos n).ne', a211417_mul_den]
  have hsum : (∑ k ∈ Finset.Ico 1 B, fStep n (p ^ k)) + multiplicity p (a211417Den n) =
      multiplicity p (a211417Num n) := by
    rw [multiplicity_a211417Den p n B hB_pos hB, multiplicity_a211417Num p n B hB_pos hB,
        ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold fStep
    exact Nat.sub_add_cancel (fStep_sum_le n (p ^ k) (pow_pos (Fact.out : p.Prime).pos k))
  omega

/-! ### Helper lemmas for finding tail prime powers and counting subsets -/

private lemma exists_pow_in_interval (p M : ℕ) (hp : 2 ≤ p) (hM : 1 ≤ M) :
    ∃ k : ℕ, 1 ≤ k ∧ M < p ^ k ∧ p ^ k ≤ p * M := by
  have hex : ∃ k : ℕ, M < p ^ k := ⟨M + 1, by
    calc M < 2 ^ M := Nat.lt_two_pow_self
      _ ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ M)
      _ ≤ p ^ (M + 1) := Nat.pow_le_pow_left hp _⟩
  let k := Nat.find hex
  have hk_gt : M < p ^ k := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk_gt
    omega
  have hk_prev : p ^ (k - 1) ≤ M := by
    have hlt : k - 1 < k := by omega
    have := Nat.find_min hex hlt
    omega
  refine ⟨k, hk_pos, hk_gt, ?_⟩
  have hpow : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow]
  exact Nat.mul_le_mul_left p hk_prev

private lemma card_le_sum_fStep {p n B : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Ico 1 B) (h1 : ∀ k ∈ S, fStep n (p ^ k) = 1) :
    S.card ≤ ∑ k ∈ Finset.Ico 1 B, fStep n (p ^ k) := by
  calc S.card = ∑ _k ∈ S, 1 := by simp
    _ = ∑ k ∈ S, fStep n (p ^ k) := Finset.sum_congr rfl (fun k hk => (h1 k hk).symm)
    _ ≤ ∑ k ∈ Finset.Ico 1 B, fStep n (p ^ k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)

private lemma pow_le_of_multiplicity (p m : ℕ) (hm : m ≠ 0) :
    p ^ multiplicity p m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (pow_multiplicity_dvd p m)

private lemma pow_dvd_of_le_multiplicity (p m k : ℕ) (hk : k ≤ multiplicity p m) :
    p ^ k ∣ m :=
  (Nat.pow_dvd_pow p hk).trans (pow_multiplicity_dvd p m)

/-! ### Conjecture 1: `(2n + 1) ∣ 7 * a(n)` -/

lemma multiplicity_two_mul_add_one_le (p : ℕ) [Fact p.Prime] (n : ℕ) :
    multiplicity p (2 * n + 1) ≤ multiplicity p (7 * a211417 n) := by
  have hp : p.Prime := Fact.out
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : multiplicity p 1 = 0 := multiplicity_eq_zero_of_not_dvd (by
      intro h; have := Nat.le_of_dvd (by decide) h; exact absurd this (by have := hp.two_le; omega))
    simp [h0]
  set e := multiplicity p (2 * n + 1)
  have hn1 : 1 ≤ n := by omega
  by_cases he0 : e = 0
  · rw [he0]; exact Nat.zero_le _
  have he1 : 1 ≤ e := by omega
  have hpe_le : p ^ e ≤ 2 * n + 1 := pow_le_of_multiplicity p (2 * n + 1) (by omega)
  set B := 30 * n + 1
  have hB : 30 * n < p ^ B := lt_prime_pow_bound p hp (30 * n)
  have heB : e < B := by
    by_contra h
    have : p ^ B ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  rw [Nat.multiplicity_mul (by decide) (a211417_pos n).ne',
      multiplicity_a211417 p n B (by omega) hB]
  have hp_ne_2 : p ≠ 2 := by
    intro h2
    have hdvd : 2 ∣ 2 * n + 1 := by
      have := pow_dvd_of_le_multiplicity p (2 * n + 1) 1 he1
      simp [h2] at this
    omega
  by_cases hp11 : 11 ≤ p
  · have hcard : (Finset.Ico 1 (e + 1)).card = e := by simp
    calc e = (Finset.Ico 1 (e + 1)).card := hcard.symm
      _ ≤ ∑ k ∈ Finset.Ico 1 B, fStep n (p ^ k) := by
        apply card_le_sum_fStep
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          apply fStep_eq_one_of_dvd_two_mul_add_one n (p ^ k)
          · calc 8 ≤ 11 := by decide
              _ ≤ p := hp11
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk.1
          · exact pow_dvd_of_le_multiplicity p (2 * n + 1) k (by omega)
      _ ≤ multiplicity p 7 + ∑ k ∈ Finset.Ico 1 B, fStep n (p ^ k) := Nat.le_add_left _ _
  · have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 := by
      have h2 := hp.two_le
      have hlt : p < 11 := by omega
      interval_cases p
      · exact absurd rfl hp_ne_2
      · left; rfl
      · exact absurd hp (by decide)
      · right; left; rfl
      · exact absurd hp (by decide)
      · right; right; rfl
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
    rcases hp_cases with rfl | rfl | rfl
    · obtain ⟨k1, hk1_pos, hk1_gt, hk1_le⟩ :=
        exists_pow_in_interval 3 (5 * n) (by decide) (by omega)
      have hk1_gt_e : e < k1 := by
        by_contra h
        have : 3 ^ k1 ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hk1_lt_B : k1 < B := by
        by_contra h
        have : 3 ^ B ≤ 3 ^ k1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      let S := insert k1 (Finset.Ico 2 (e + 1))
      have hk1_not_mem : k1 ∉ Finset.Ico 2 (e + 1) := by simp only [Finset.mem_Ico]; omega
      have hScard : S.card = e := by
        rw [Finset.card_insert_of_notMem hk1_not_mem, Nat.card_Ico]; omega
      calc e = S.card := hScard.symm
        _ ≤ ∑ k ∈ Finset.Ico 1 B, fStep n (3 ^ k) := by
          apply card_le_sum_fStep
          · intro k hk
            simp only [S, Finset.mem_insert, Finset.mem_Ico] at hk ⊢
            rcases hk with rfl | hk <;> omega
          · intro k hk
            simp only [S, Finset.mem_insert, Finset.mem_Ico] at hk
            rcases hk with hk_eq | hk
            · rw [hk_eq]; exact fStep_eq_one_of_range n (3 ^ k1) hk1_gt (by omega)
            · apply fStep_eq_one_of_dvd_two_mul_add_one n (3 ^ k)
              · calc 8 ≤ 3 ^ 2 := by decide
                  _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk.1
              · exact pow_dvd_of_le_multiplicity 3 (2 * n + 1) k (by omega)
        _ ≤ multiplicity 3 7 + ∑ k ∈ Finset.Ico 1 B, fStep n (3 ^ k) := Nat.le_add_left _ _
    · obtain ⟨k1, hk1_pos, hk1_gt, hk1_le⟩ :=
        exists_pow_in_interval 5 (5 * n) (by decide) (by omega)
      have hk1_gt_e : e < k1 := by
        by_contra h
        have : 5 ^ k1 ≤ 5 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hk1_lt_B : k1 < B := by
        by_contra h
        have : 5 ^ B ≤ 5 ^ k1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      let S := insert k1 (Finset.Ico 2 (e + 1))
      have hk1_not_mem : k1 ∉ Finset.Ico 2 (e + 1) := by simp only [Finset.mem_Ico]; omega
      have hScard : S.card = e := by
        rw [Finset.card_insert_of_notMem hk1_not_mem, Nat.card_Ico]; omega
      calc e = S.card := hScard.symm
        _ ≤ ∑ k ∈ Finset.Ico 1 B, fStep n (5 ^ k) := by
          apply card_le_sum_fStep
          · intro k hk
            simp only [S, Finset.mem_insert, Finset.mem_Ico] at hk ⊢
            rcases hk with rfl | hk <;> omega
          · intro k hk
            simp only [S, Finset.mem_insert, Finset.mem_Ico] at hk
            rcases hk with hk_eq | hk
            · rw [hk_eq]; exact fStep_eq_one_of_range n (5 ^ k1) hk1_gt (by omega)
            · apply fStep_eq_one_of_dvd_two_mul_add_one n (5 ^ k)
              · calc 8 ≤ 5 ^ 2 := by decide
                  _ ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) hk.1
              · exact pow_dvd_of_le_multiplicity 5 (2 * n + 1) k (by omega)
        _ ≤ multiplicity 5 7 + ∑ k ∈ Finset.Ico 1 B, fStep n (5 ^ k) := Nat.le_add_left _ _
    · have hv7 : multiplicity 7 7 = 1 := Nat.Prime.multiplicity_self
      rw [hv7]
      have hsum : e - 1 ≤ ∑ k ∈ Finset.Ico 1 B, fStep n (7 ^ k) := by
        have hcard : (Finset.Ico 2 (e + 1)).card = e - 1 := by simp
        rw [← hcard]
        apply card_le_sum_fStep
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          apply fStep_eq_one_of_dvd_two_mul_add_one n (7 ^ k)
          · calc 8 ≤ 7 ^ 2 := by decide
              _ ≤ 7 ^ k := Nat.pow_le_pow_right (by decide) hk.1
          · exact pow_dvd_of_le_multiplicity 7 (2 * n + 1) k (by omega)
      omega

theorem bala_2n_add_1 (n : ℕ) : (2 * n + 1) ∣ 7 * a211417 n := by
  rw [← Nat.factorization_le_iff_dvd (by omega) (mul_ne_zero (by decide) (a211417_pos n).ne')]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    exact multiplicity_two_mul_add_one_le p n
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ### Conjecture 2: `(3n + 1) ∣ a(n)` -/

lemma multiplicity_three_mul_add_one_le (p : ℕ) [Fact p.Prime] (n : ℕ) :
    multiplicity p (3 * n + 1) ≤ multiplicity p (a211417 n) := by
  have hp : p.Prime := Fact.out
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : multiplicity p 1 = 0 := multiplicity_eq_zero_of_not_dvd (by
      intro h; have := Nat.le_of_dvd (by decide) h; exact absurd this (by have := hp.two_le; omega))
    simp [h0]
  set e := multiplicity p (3 * n + 1)
  have hn1 : 1 ≤ n := by omega
  by_cases he0 : e = 0
  · rw [he0]; exact Nat.zero_le _
  have he1 : 1 ≤ e := by omega
  have hpe_le : p ^ e ≤ 3 * n + 1 := pow_le_of_multiplicity p (3 * n + 1) (by omega)
  set B := 30 * n + 1
  have hB : 30 * n < p ^ B := lt_prime_pow_bound p hp (30 * n)
  have heB : e < B := by
    by_contra h
    have : p ^ B ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  rw [multiplicity_a211417 p n B (by omega) hB]
  have hp_ne_3 : p ≠ 3 := by
    intro h3
    have hdvd : 3 ∣ 3 * n + 1 := by
      have := pow_dvd_of_le_multiplicity p (3 * n + 1) 1 he1
      simpa [h3] using this
    omega
  by_cases hp7 : 7 ≤ p
  · have hcard : (Finset.Ico 1 (e + 1)).card = e := by simp
    rw [← hcard]
    apply card_le_sum_fStep
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      apply fStep_eq_one_of_dvd_three_mul_add_one n (p ^ k)
      · by_cases hp10 : 10 ≤ p
        · right; right
          calc 10 ≤ p := hp10
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk.1
        · have hp_eq7 : p = 7 := by
            have : p < 10 := by omega
            interval_cases p
            · rfl
            · exact absurd hp (by decide)
            · exact absurd hp (by decide)
          subst hp_eq7
          by_cases hk1 : k = 1
          · subst hk1; right; left; decide
          · right; right
            calc 10 ≤ 7 ^ 2 := by decide
              _ ≤ 7 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      · exact pow_dvd_of_le_multiplicity p (3 * n + 1) k (by omega)
  · have hp_cases : p = 2 ∨ p = 5 := by
      have h2 := hp.two_le
      have hlt : p < 7 := by omega
      interval_cases p
      · left; rfl
      · exact absurd rfl hp_ne_3
      · exact absurd hp (by decide)
      · right; rfl
      · exact absurd hp (by decide)
    rcases hp_cases with rfl | rfl
    · obtain ⟨k1, hk1_pos, hk1_gt, hk1_le⟩ :=
        exists_pow_in_interval 2 (5 * n + 1) (by decide) (by omega)
      have hk1_gt_e : e < k1 := by
        by_contra h
        have : 2 ^ k1 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hk1_succ_le : 2 ^ (k1 + 1) ≤ 30 * n := by
        rw [pow_succ]; omega
      have hk1_succ_lt_B : k1 + 1 < B := by
        by_contra h
        have : 2 ^ B ≤ 2 ^ (k1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      let S0 := ((Finset.Ico 1 (e + 1)).erase 1).erase 3
      let S := insert k1 (insert (k1 + 1) S0)
      have hk1_not_S0 : k1 ∉ S0 := by
        simp only [S0, Finset.mem_erase, Finset.mem_Ico]; omega
      have hk1s_not_S0 : k1 + 1 ∉ S0 := by
        simp only [S0, Finset.mem_erase, Finset.mem_Ico]; omega
      have hk1_ne_s : k1 ≠ k1 + 1 := by omega
      have hS0_card : e - 2 ≤ S0.card := by
        have h1 : (Finset.Ico 1 (e + 1)).card = e := by simp
        have h2 : ((Finset.Ico 1 (e + 1)).erase 1).card ≥ e - 1 := by
          have := Finset.pred_card_le_card_erase (s := Finset.Ico 1 (e + 1)) (a := 1)
          omega
        have h3 : S0.card ≥ ((Finset.Ico 1 (e + 1)).erase 1).card - 1 :=
          Finset.pred_card_le_card_erase
        omega
      have hS_card : e ≤ S.card := by
        rw [Finset.card_insert_of_notMem (by simp [hk1_not_S0]),
            Finset.card_insert_of_notMem hk1s_not_S0]
        omega
      calc e ≤ S.card := hS_card
        _ ≤ ∑ k ∈ Finset.Ico 1 B, fStep n (2 ^ k) := by
          apply card_le_sum_fStep
          · intro k hk
            simp only [S, S0, Finset.mem_insert, Finset.mem_erase, Finset.mem_Ico] at hk ⊢
            rcases hk with rfl | rfl | ⟨_, _, h1, h2⟩ <;> omega
          · intro k hk
            simp only [S, S0, Finset.mem_insert, Finset.mem_erase, Finset.mem_Ico] at hk
            rcases hk with hk_eq | hk_eq | ⟨hne3, hne1, hk1, hke⟩
            · rw [hk_eq]; exact fStep_eq_one_of_range n (2 ^ k1) (by omega) (by omega)
            · rw [hk_eq]; exact fStep_eq_one_of_range n (2 ^ (k1 + 1))
                (by rw [pow_succ]; omega) hk1_succ_le
            · apply fStep_eq_one_of_dvd_three_mul_add_one n (2 ^ k)
              · by_cases hk2 : k = 2
                · subst hk2; left; decide
                · right; right
                  calc 10 ≤ 2 ^ 4 := by decide
                    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
              · exact pow_dvd_of_le_multiplicity 2 (3 * n + 1) k (by omega)
    · obtain ⟨k1, hk1_pos, hk1_gt, hk1_le⟩ :=
        exists_pow_in_interval 5 (5 * n) (by decide) (by omega)
      have hk1_gt_e : e < k1 := by
        by_contra h
        have : 5 ^ k1 ≤ 5 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hk1_lt_B : k1 < B := by
        by_contra h
        have : 5 ^ B ≤ 5 ^ k1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      let S := insert k1 (Finset.Ico 2 (e + 1))
      have hk1_not_mem : k1 ∉ Finset.Ico 2 (e + 1) := by simp only [Finset.mem_Ico]; omega
      have hScard : S.card = e := by
        rw [Finset.card_insert_of_notMem hk1_not_mem, Nat.card_Ico]; omega
      calc e = S.card := hScard.symm
        _ ≤ ∑ k ∈ Finset.Ico 1 B, fStep n (5 ^ k) := by
          apply card_le_sum_fStep
          · intro k hk
            simp only [S, Finset.mem_insert, Finset.mem_Ico] at hk ⊢
            rcases hk with rfl | hk <;> omega
          · intro k hk
            simp only [S, Finset.mem_insert, Finset.mem_Ico] at hk
            rcases hk with hk_eq | hk
            · rw [hk_eq]; exact fStep_eq_one_of_range n (5 ^ k1) hk1_gt (by omega)
            · apply fStep_eq_one_of_dvd_three_mul_add_one n (5 ^ k)
              · right; right
                calc 10 ≤ 5 ^ 2 := by decide
                  _ ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) hk.1
              · exact pow_dvd_of_le_multiplicity 5 (3 * n + 1) k (by omega)

theorem bala_3n_add_1 (n : ℕ) : (3 * n + 1) ∣ a211417 n := by
  rw [← Nat.factorization_le_iff_dvd (by omega) (a211417_pos n).ne']
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    exact multiplicity_three_mul_add_one_le p n
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ### Conjecture 3: `(5n + 1) ∣ a(n)` -/

lemma multiplicity_five_mul_add_one_le (p : ℕ) [Fact p.Prime] (n : ℕ) :
    multiplicity p (5 * n + 1) ≤ multiplicity p (a211417 n) := by
  have hp : p.Prime := Fact.out
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : multiplicity p 1 = 0 := multiplicity_eq_zero_of_not_dvd (by
      intro h; have := Nat.le_of_dvd (by decide) h; exact absurd this (by have := hp.two_le; omega))
    simp [h0]
  set e := multiplicity p (5 * n + 1)
  have hn1 : 1 ≤ n := by omega
  by_cases he0 : e = 0
  · rw [he0]; exact Nat.zero_le _
  have he1 : 1 ≤ e := by omega
  have hpe_le : p ^ e ≤ 5 * n + 1 := pow_le_of_multiplicity p (5 * n + 1) (by omega)
  set B := 30 * n + 1
  have hB : 30 * n < p ^ B := lt_prime_pow_bound p hp (30 * n)
  have heB : e < B := by
    by_contra h
    have : p ^ B ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  rw [multiplicity_a211417 p n B (by omega) hB]
  have hp_ne_5 : p ≠ 5 := by
    intro h5
    have hdvd : 5 ∣ 5 * n + 1 := by
      have := pow_dvd_of_le_multiplicity p (5 * n + 1) 1 he1
      simpa [h5] using this
    omega
  by_cases hp7 : 7 ≤ p
  · have hcard : (Finset.Ico 1 (e + 1)).card = e := by simp
    rw [← hcard]
    apply card_le_sum_fStep
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      apply fStep_eq_one_of_dvd_five_mul_add_one n (p ^ k)
      · calc 6 ≤ 7 := by decide
          _ ≤ p := hp7
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk.1
      · exact pow_dvd_of_le_multiplicity p (5 * n + 1) k (by omega)
  · have hp_cases : p = 2 ∨ p = 3 := by
      have h2 := hp.two_le
      have hlt : p < 7 := by omega
      interval_cases p
      · left; rfl
      · right; rfl
      · exact absurd hp (by decide)
      · exact absurd rfl hp_ne_5
      · exact absurd hp (by decide)
    rcases hp_cases with rfl | rfl
    · obtain ⟨k1, hk1_pos, hk1_gt, hk1_le⟩ :=
        exists_pow_in_interval 2 (5 * n + 1) (by decide) (by omega)
      have hk1_gt_e : e < k1 := by
        by_contra h
        have : 2 ^ k1 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hk1_succ_le : 2 ^ (k1 + 1) ≤ 30 * n := by
        rw [pow_succ]; omega
      have hk1_succ_lt_B : k1 + 1 < B := by
        by_contra h
        have : 2 ^ B ≤ 2 ^ (k1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      let S := insert k1 (insert (k1 + 1) (Finset.Ico 3 (e + 1)))
      have hk1_not : k1 ∉ Finset.Ico 3 (e + 1) := by simp only [Finset.mem_Ico]; omega
      have hk1s_not : k1 + 1 ∉ Finset.Ico 3 (e + 1) := by simp only [Finset.mem_Ico]; omega
      have hS_card : e ≤ S.card := by
        rw [Finset.card_insert_of_notMem (by simp [hk1_not]),
            Finset.card_insert_of_notMem hk1s_not, Nat.card_Ico]
        omega
      calc e ≤ S.card := hS_card
        _ ≤ ∑ k ∈ Finset.Ico 1 B, fStep n (2 ^ k) := by
          apply card_le_sum_fStep
          · intro k hk
            simp only [S, Finset.mem_insert, Finset.mem_Ico] at hk ⊢
            rcases hk with rfl | rfl | hk <;> omega
          · intro k hk
            simp only [S, Finset.mem_insert, Finset.mem_Ico] at hk
            rcases hk with hk_eq | hk_eq | hk
            · rw [hk_eq]; exact fStep_eq_one_of_range n (2 ^ k1) (by omega) (by omega)
            · rw [hk_eq]; exact fStep_eq_one_of_range n (2 ^ (k1 + 1))
                (by rw [pow_succ]; omega) hk1_succ_le
            · apply fStep_eq_one_of_dvd_five_mul_add_one n (2 ^ k)
              · calc 6 ≤ 2 ^ 3 := by decide
                  _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk.1
              · exact pow_dvd_of_le_multiplicity 2 (5 * n + 1) k (by omega)
    · obtain ⟨k1, hk1_pos, hk1_gt, hk1_le⟩ :=
        exists_pow_in_interval 3 (5 * n + 1) (by decide) (by omega)
      have hk1_gt_e : e < k1 := by
        by_contra h
        have : 3 ^ k1 ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hk1_lt_B : k1 < B := by
        by_contra h
        have : 3 ^ B ≤ 3 ^ k1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      let S := insert k1 (Finset.Ico 2 (e + 1))
      have hk1_not : k1 ∉ Finset.Ico 2 (e + 1) := by simp only [Finset.mem_Ico]; omega
      have hScard : S.card = e := by
        rw [Finset.card_insert_of_notMem hk1_not, Nat.card_Ico]; omega
      calc e = S.card := hScard.symm
        _ ≤ ∑ k ∈ Finset.Ico 1 B, fStep n (3 ^ k) := by
          apply card_le_sum_fStep
          · intro k hk
            simp only [S, Finset.mem_insert, Finset.mem_Ico] at hk ⊢
            rcases hk with rfl | hk <;> omega
          · intro k hk
            simp only [S, Finset.mem_insert, Finset.mem_Ico] at hk
            rcases hk with hk_eq | hk
            · rw [hk_eq]; exact fStep_eq_one_of_range n (3 ^ k1) (by omega) (by omega)
            · apply fStep_eq_one_of_dvd_five_mul_add_one n (3 ^ k)
              · calc 6 ≤ 3 ^ 2 := by decide
                  _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk.1
              · exact pow_dvd_of_le_multiplicity 3 (5 * n + 1) k (by omega)

theorem bala_5n_add_1 (n : ℕ) : (5 * n + 1) ∣ a211417 n := by
  rw [← Nat.factorization_le_iff_dvd (by omega) (a211417_pos n).ne']
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    exact multiplicity_five_mul_add_one_le p n
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ### Conjecture 4 (Combined Master Conjecture): `(2n+1)(3n+1)(5n+1) ∣ 42 * a(n)` -/

theorem bala_combined (n : ℕ) :
    (2 * n + 1) * (3 * n + 1) * (5 * n + 1) ∣ 42 * a211417 n := by
  have hden_ne : (2 * n + 1) * (3 * n + 1) * (5 * n + 1) ≠ 0 := by positivity
  have hnum_ne : 42 * a211417 n ≠ 0 := mul_ne_zero (by decide) (a211417_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hden_ne hnum_ne]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    rw [Nat.multiplicity_mul (mul_ne_zero (by omega) (by omega)) (by omega),
        Nat.multiplicity_mul (by omega) (by omega),
        Nat.multiplicity_mul (by decide) (a211417_pos n).ne']
    have h2 := multiplicity_two_mul_add_one_le p n
    rw [Nat.multiplicity_mul (by decide) (a211417_pos n).ne'] at h2
    have h3 := multiplicity_three_mul_add_one_le p n
    have h5 := multiplicity_five_mul_add_one_le p n
    have h42 : 42 = 2 * 3 * 7 := by decide
    have hv42 : multiplicity p 42 = multiplicity p 2 + multiplicity p 3 + multiplicity p 7 := by
      rw [h42, Nat.multiplicity_mul (by decide) (by decide),
          Nat.multiplicity_mul (by decide) (by decide)]
    rw [hv42]
    by_cases hp2 : p = 2
    · subst hp2
      have hv2_2n : multiplicity 2 (2 * n + 1) = 0 :=
        multiplicity_eq_zero_of_not_dvd (by omega)
      have hmin : min (multiplicity 2 (3 * n + 1)) (multiplicity 2 (5 * n + 1)) ≤ 1 := by
        by_contra hlt
        push Not at hlt
        have hd3 : 4 ∣ 3 * n + 1 := pow_dvd_of_le_multiplicity 2 (3 * n + 1) 2 (by omega)
        have hd5 : 4 ∣ 5 * n + 1 := pow_dvd_of_le_multiplicity 2 (5 * n + 1) 2 (by omega)
        omega
      have hv2_2 : multiplicity 2 2 = 1 := Nat.Prime.multiplicity_self
      omega
    · by_cases hp3 : p = 3
      · subst hp3
        have hv3_3n : multiplicity 3 (3 * n + 1) = 0 :=
          multiplicity_eq_zero_of_not_dvd (by omega)
        have hmin : min (multiplicity 3 (2 * n + 1)) (multiplicity 3 (5 * n + 1)) ≤ 1 := by
          by_contra hlt
          push Not at hlt
          have hd2 : 9 ∣ 2 * n + 1 := pow_dvd_of_le_multiplicity 3 (2 * n + 1) 2 (by omega)
          have hd5 : 9 ∣ 5 * n + 1 := pow_dvd_of_le_multiplicity 3 (5 * n + 1) 2 (by omega)
          omega
        have hv3_3 : multiplicity 3 3 = 1 := Nat.Prime.multiplicity_self
        omega
      · have hp5 : 5 ≤ p := by
          have := hp.two_le
          by_contra hlt
          have : p = 4 := by omega
          subst this; exact absurd hp (by decide)
        have hnot23 : ¬ (p ∣ 2 * n + 1 ∧ p ∣ 3 * n + 1) := by
          rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          have heq : p * (3 * a) = p * (2 * b) + 1 := by linarith
          have : p ∣ 1 := ⟨3 * a - 2 * b, by rw [Nat.mul_sub_left_distrib]; omega⟩
          exact absurd (Nat.le_of_dvd (by decide) this) (by omega)
        have hnot25 : ¬ (p ∣ 2 * n + 1 ∧ p ∣ 5 * n + 1) := by
          rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          have heq : p * (5 * a) = p * (2 * b) + 3 := by linarith
          have : p ∣ 3 := ⟨5 * a - 2 * b, by rw [Nat.mul_sub_left_distrib]; omega⟩
          exact absurd (Nat.le_of_dvd (by decide) this) (by omega)
        have hnot35 : ¬ (p ∣ 3 * n + 1 ∧ p ∣ 5 * n + 1) := by
          rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          have heq : p * (5 * a) = p * (3 * b) + 2 := by linarith
          have : p ∣ 2 := ⟨5 * a - 3 * b, by rw [Nat.mul_sub_left_distrib]; omega⟩
          exact absurd (Nat.le_of_dvd (by decide) this) (by omega)
        by_cases d2 : p ∣ 2 * n + 1
        · have v3 : multiplicity p (3 * n + 1) = 0 :=
            multiplicity_eq_zero_of_not_dvd (fun d3 => hnot23 ⟨d2, d3⟩)
          have v5 : multiplicity p (5 * n + 1) = 0 :=
            multiplicity_eq_zero_of_not_dvd (fun d5 => hnot25 ⟨d2, d5⟩)
          omega
        · have v2 : multiplicity p (2 * n + 1) = 0 := multiplicity_eq_zero_of_not_dvd d2
          by_cases d3 : p ∣ 3 * n + 1
          · have v5 : multiplicity p (5 * n + 1) = 0 :=
              multiplicity_eq_zero_of_not_dvd (fun d5 => hnot35 ⟨d3, d5⟩)
            omega
          · have v3 : multiplicity p (3 * n + 1) = 0 := multiplicity_eq_zero_of_not_dvd d3
            omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OEIS_A211417

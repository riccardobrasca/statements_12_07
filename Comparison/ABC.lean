import FormalConjectures.Wikipedia.ABC
import Statements.AbcInequalityRationals

namespace Comparison.ABC

open AbcInequalityRationals AbcInequalityRationals.AbcStatement

theorem radical_eq (m : ℕ) : ABC.radical m = naturalRadical m := rfl

theorem one_le_naturalRadical (m : ℕ) : 1 ≤ naturalRadical m :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ hp =>
    (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem coprime_of_pairwise {a b c : ℕ} (ha : 0 < a)
    (h : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime) (habc : a + b = c) : a.Coprime b := by
  by_cases hab : a = b
  · subst hab
    have hac : a ≠ c := by omega
    have hcop : a.Coprime c := h (by simp) (by simp) hac
    subst habc
    have h1 : a = 1 := by simpa [Nat.Coprime] using hcop
    simp [h1]
  · exact h (by simp) (by simp) hab

theorem lt_constant_mul (h : Statement) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) < K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨(tower 3 (12 * n + 90) : ℕ) + 1, by positivity, fun a b c ha hb hab habc => ?_⟩
  have h1 : (c : ℝ) ≤ (tower 3 (12 * n + 90) : ℕ) *
      (naturalRadical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := h n a b c ha hb hab habc
  have hr : (1 : ℝ) ≤ naturalRadical (a * b * c) := by
    exact_mod_cast one_le_naturalRadical (a * b * c)
  have h2 : (naturalRadical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) ≤
      (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have h3 : 0 < (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_pos_of_pos (by linarith) _
  have h4 : (0 : ℝ) ≤ (tower 3 (12 * n + 90) : ℕ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2 h4]

theorem abc_variants_lt_constant_mul (h : Statement) :
    type_of% @ABC.abc.variants.lt_constant_mul := by
  intro ε hε
  obtain ⟨K, -, hK⟩ := lt_constant_mul h ε hε
  exact ⟨K, fun a b c ha hb _ hcop habc =>
    hK a b c ha hb (coprime_of_pairwise ha hcop habc) habc⟩

theorem abc (h : Statement) : type_of% @ABC.abc := by
  intro ε hε
  obtain ⟨K, hK0, hK⟩ := lt_constant_mul h (ε / 2) (half_pos hε)
  refine Set.Finite.subset ((Set.finite_Iio ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊).prod
    ((Set.finite_Iio ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊).prod
      (Set.finite_Iio ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊))) ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, -, hcop, habc, hlt⟩
  have h1 := hK a b c ha hb (coprime_of_pairwise ha hcop habc) habc
  rw [radical_eq] at hlt
  have hr1 : (1 : ℝ) ≤ naturalRadical (a * b * c) := by
    exact_mod_cast one_le_naturalRadical (a * b * c)
  generalize (naturalRadical (a * b * c) : ℝ) = r at h1 hlt hr1
  have hr0 : 0 < r := by linarith
  have h2 : r ^ (1 + ε) = r ^ (1 + ε / 2) * r ^ (ε / 2) := by
    rw [← Real.rpow_add hr0]
    ring_nf
  have hpos : 0 < r ^ (1 + ε / 2) := Real.rpow_pos_of_pos hr0 _
  have h3 : r ^ (ε / 2) < K := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hpos.le
    linarith
  have h4 : r < K ^ (2 / ε) := by
    have := Real.rpow_lt_rpow (Real.rpow_nonneg hr0.le _) h3 (show 0 < 2 / ε by positivity)
    rwa [← Real.rpow_mul hr0.le, show ε / 2 * (2 / ε) = 1 by field_simp, Real.rpow_one] at this
  have h5 : (c : ℝ) < K * (K ^ (2 / ε)) ^ (1 + ε / 2) :=
    h1.trans_le (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr0.le h4.le (by positivity)) hK0.le)
  have hc : c < ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊ := by
    exact_mod_cast h5.trans_le (Nat.le_ceil _)
  simp only [Set.mem_prod, Set.mem_Iio]
  omega

theorem abc_variants_quality (h : Statement) : type_of% @ABC.abc.variants.quality := by
  intro ε hε
  refine (abc h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hcop, habc, hq⟩
  refine ⟨ha, hb, hc, hcop, habc, ?_⟩
  have hr1 : (1 : ℝ) ≤ ABC.radical (a * b * c) := by
    exact_mod_cast one_le_naturalRadical (a * b * c)
  rcases (Real.log_nonneg hr1).eq_or_lt with h0 | hpos
  · rw [gt_iff_lt, ABC.quality, ← h0, div_zero] at hq
    linarith
  · rw [gt_iff_lt, ABC.quality, lt_div_iff₀ hpos] at hq
    rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    calc Real.exp ((1 + ε) * Real.log (ABC.radical (a * b * c)))
        < Real.exp (Real.log c) := Real.exp_lt_exp.mpr hq
      _ = c := Real.exp_log (by exact_mod_cast hc)

end Comparison.ABC

/-- info: 'Comparison.ABC.abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Comparison.ABC.abc

/--
info: 'Comparison.ABC.abc_variants_lt_constant_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Comparison.ABC.abc_variants_lt_constant_mul

/--
info: 'Comparison.ABC.abc_variants_quality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Comparison.ABC.abc_variants_quality

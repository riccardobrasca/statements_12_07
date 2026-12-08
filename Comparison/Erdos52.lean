import FormalConjectures.ErdosProblems.«52»
import Statements.ErdosSzemeredi

namespace Comparison.Erdos52

open ErdosSzemeredi ErdosSzemeredi.AbcStatement ErdosSzemeredi.Corollaries.SumProduct
  ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm

open scoped Pointwise

theorem tower_succ_pos (h x : ℕ) : 0 < tower (h + 1) x := by
  simp [tower]

theorem sums_two (A : Finset ℚ) : sums 2 A = A + A := by
  ext x
  simp only [sums, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_add, Fin.sum_univ_two]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, hf 0, f 1, hf 1, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨![a, b], by simp [Fin.forall_fin_two, ha, hb], by simp⟩

theorem prods_two (A : Finset ℚ) : prods 2 A = A * A := by
  ext x
  simp only [prods, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_mul, Fin.prod_univ_two]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, hf 0, f 1, hf 1, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨![a, b], by simp [Fin.forall_fin_two, ha, hb], by simp⟩

theorem erdos_52 (h : Statement) : type_of% @Erdos52.erdos_52 := by
  intro ε hε hε1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hc0 : (0 : ℝ) < (tower 9 (10 ^ 9 * 2 ^ 4 * (n + 1) ^ 2 + 1 + 1) : ℕ) := by
    exact_mod_cast tower_succ_pos _ _
  refine ⟨1 / (tower 9 (10 ^ 9 * 2 ^ 4 * (n + 1) ^ 2 + 1 + 1) : ℕ), by positivity, fun A => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [Finset.card_empty, Nat.cast_zero, Real.zero_rpow (by linarith : (2 - ε) ≠ 0), mul_zero]
    exact le_max_of_le_left (Nat.cast_nonneg _)
  have key := h.2 2 1 n le_rfl ℚ (by simp) (A.image (Int.castRingHom ℚ)) (hA.image _)
  rw [sums_two, prods_two, ← Finset.image_add, ← Finset.image_mul,
    Finset.card_image_of_injective _ (Int.castRingHom ℚ).injective_int,
    Finset.card_image_of_injective _ (Int.castRingHom ℚ).injective_int,
    Finset.card_image_of_injective _ (Int.castRingHom ℚ).injective_int] at key
  have hA1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
  have hle : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ (((2 : ℕ) : ℝ) - 1 / ((n : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hA1 (by push_cast; linarith)
  rw [ge_iff_le, one_div, inv_mul_le_iff₀ hc0]
  exact hle.trans key

/-- info: 'Comparison.Erdos52.erdos_52' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Comparison.Erdos52.erdos_52

end Comparison.Erdos52

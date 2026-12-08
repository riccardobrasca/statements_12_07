import FormalConjectures.Paper.SerreUniformity
import Statements.SerreUniformityQuestion

namespace Comparison.Serre

open WeierstrassCurve

open scoped Classical MatrixGroups

theorem hasFullTorsionAction (E : WeierstrassCurve ℚ) (p : ℕ)
    (h : ∃ e : (Fin 2 → ZMod p) →+ (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
      (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
      ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ v,
        Affine.Point.map (W' := E) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e v) =
          e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)) :
    SerreUniformity.HasFullTorsionAction E p := by
  obtain ⟨e, ⟨hinj, hsurj⟩, hgal⟩ := h
  intro f
  let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
  have hmem : ∀ v, e v ∈ T := fun v =>
    AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [← map_nsmul, ZModModule.char_nsmul_eq_zero p v, map_zero])
  let ē : (Fin 2 → ZMod p) ≃+ T := AddEquiv.ofBijective (e.codRestrict T hmem)
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun P => by
      obtain ⟨v, hv⟩ := hsurj P.1 (AddSubgroup.torsionBy.nsmul_iff.mp P.2)
      exact ⟨v, Subtype.ext hv⟩⟩
  have hē : ∀ v, (ē v).1 = e v := fun _ => rfl
  let φ : (Fin 2 → ZMod p) ≃+ (Fin 2 → ZMod p) := ē.trans (f.trans ē.symm)
  let L : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) := φ.toAddMonoidHom.toZModLinearMap p
  let L' : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
    φ.symm.toAddMonoidHom.toZModLinearMap p
  have hLL' : L ∘ₗ L' = LinearMap.id := LinearMap.ext fun v => φ.apply_symm_apply v
  have hL'L : L' ∘ₗ L = LinearMap.id := LinearMap.ext fun v => φ.symm_apply_apply v
  let g : GL (Fin 2) (ZMod p) := ⟨LinearMap.toMatrix' L, LinearMap.toMatrix' L',
    by rw [← LinearMap.toMatrix'_comp, hLL', LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp, hL'L, LinearMap.toMatrix'_id]⟩
  obtain ⟨σ, hσ⟩ := hgal g
  refine ⟨σ, fun P => ?_⟩
  obtain ⟨v, rfl⟩ := ē.surjective P
  have hv : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = ē.symm (f (ē v)) :=
    LinearMap.toMatrix'_mulVec L v
  have := hσ v
  rw [hv, ← hē (ē.symm (f (ē v))), AddEquiv.apply_symm_apply] at this
  exact this

theorem hasFullTorsionAction_of_serreUniformityRatAbove {B : ℕ}
    (h : SerreUniformityQuestion.SerreUniformityRatAbove B) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (hE : SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication E)
    {p : ℕ} (hp : p.Prime) (hB : B < p) : SerreUniformity.HasFullTorsionAction E p :=
  hasFullTorsionAction E p (h E p E.isUnit_Δ.ne_zero hE hp hB)

theorem serre_uniformity_of_cm_classification (h : SerreUniformityQuestion.Statement)
    (hCM : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ SerreUniformity.cmJInvariants →
      SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication E) :
    type_of% @SerreUniformity.serre_uniformity :=
  ⟨_, fun E _ hj _ hp hB =>
    hasFullTorsionAction_of_serreUniformityRatAbove h.2.2.2 E (hCM E hj) hp hB⟩

/--
info: 'Comparison.Serre.hasFullTorsionAction_of_serreUniformityRatAbove' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Comparison.Serre.hasFullTorsionAction_of_serreUniformityRatAbove

/--
info: 'Comparison.Serre.serre_uniformity_of_cm_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Comparison.Serre.serre_uniformity_of_cm_classification

end Comparison.Serre

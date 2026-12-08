import ExoticS4.Paper.Manifold.GenusTwoSurface

/-!
# Simultaneous conjugation of the standard pants and cuff coordinates

Complex conjugation on both pants and angular inversion on the three
cylinders agree across each of the six standard attachments.
-/

open Set Topology
open scoped ComplexConjugate

noncomputable section
namespace ExoticS4.KnotBar.StandardMarking

private def conjPants (z : planarPants) : planarPants :=
  ⟨conj (z:ℂ), by
    change conj (z:ℂ) ≠ 0 ∧ conj (z:ℂ) ≠ 1
    exact ⟨fun h ↦ z.property.1 (by simpa using congrArg conj h),
      fun h ↦ z.property.2 (by simpa using congrArg conj h)⟩⟩

private def lc (x : CuffPieces) : MarkedSurface := cuffInclusion x.1 (cuffAngleFlip x.2)
private def rc (z : PantsPieces) : MarkedSurface := pantsInclusion z.1 (conjPants z.2)

private theorem conj_endCoord (r : Fin 3) (z : planarPants) :
    conj (endCoord r z) = endCoord r (conjPants z) := by
  have h₂ : conj (2:ℂ) = 2 := by rw [show (2:ℂ)=1+1 from by norm_num,map_add,map_one]
  fin_cases r <;> simp [endCoord,conjPants,h₂]

private theorem conj_cuffDisk (b : Bool) (x : Circle × ℝ) :
    conj (cuffDisk (legFlip b x)) = cuffDisk (legFlip b (cuffAngleFlip x)) := by
  have h (r : ℝ) (w : Circle) : conj ((r:ℂ) * (w:ℂ)) = (r:ℂ) * ((w⁻¹:Circle):ℂ) := by
    rw [map_mul,Complex.conj_ofReal,Circle.coe_inv_eq_conj]
  cases b
  · exact h _ _
  · exact h _ _

private theorem compat : ∀ x ∈ markingGlue.source, rc (markingGlue x) = lc x := by
  intro x hx
  let z := markingGlue x
  have h : cuffInclusion x.1 x.2 = pantsInclusion z.1 z.2 := OpenGlue.inl_eq_inr hx
  obtain ⟨r,hr,he⟩ := (cuffInclusion_eq_pantsInclusion ..).mp h
  apply Eq.symm
  exact (cuffInclusion_eq_pantsInclusion ..).mpr ⟨r,hr,
    (conj_cuffDisk _ _).symm.trans ((congrArg conj he).trans (conj_endCoord _ _))⟩

private def reflect : MarkedSurface → MarkedSurface := OpenGlue.lift lc rc compat

private theorem continuous_reflect : Continuous reflect := by
  apply OpenGlue.continuous_lift compat
  · exact continuous_sigma fun j ↦ (isOpenEmbedding_cuffInclusion j).continuous.comp cuffAngleFlip.continuous
  · apply continuous_sigma
    intro i
    apply (isOpenEmbedding_pantsInclusion i).continuous.comp
    exact (Complex.continuous_conj.comp continuous_subtypeVal).subtype_mk _

private theorem reflect_twice : Function.Involutive reflect := by
  intro x
  obtain ⟨⟨j,w,t⟩ | ⟨i,z⟩,rfl⟩ := OpenGlue.mk_surjective (e := markingGlue) x
  · change cuffInclusion j (w⁻¹⁻¹,t) = cuffInclusion j (w,t)
    rw [inv_inv]
  · change pantsInclusion i (conjPants (conjPants z)) = pantsInclusion i z
    exact congrArg _ (Subtype.ext (Complex.conj_conj (z:ℂ)))

/-- Complex conjugation on the whole compact marked surface. -/
def pantsConjugation : MarkedSurface ≃ₜ MarkedSurface where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_twice
  right_inv := reflect_twice
  continuous_toFun := continuous_reflect
  continuous_invFun := continuous_reflect

/-- The sign changes on every cuff bank while its signed depth is preserved. -/
theorem pantsConjugation_cuff (r : Fin 3) (w : Circle) (t : ℝ) :
    pantsConjugation (cuffInclusion r (w,t)) = cuffInclusion r (w⁻¹,t) := rfl

end ExoticS4.KnotBar.StandardMarking

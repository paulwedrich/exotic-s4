import ExoticS4.Paper.Manifold.SatelliteIntrinsicCuffMarking
import ExoticS4.Paper.Manifold.SatelliteSmoothCuffParam

/-!
# A smooth preferred perimeter on the whole compact marked satellite boundary

Every parametrization of the external cuff image extends to a global
homeomorphism preserving the two finite marked meridians. Applying this
to the smooth based representative preserves the preferred commutator.
-/

open Set Topology TauCeti Manifold
open scoped unitInterval Manifold ContDiff commutatorElement

noncomputable section
namespace ExoticS4.KnotBar.StandardMarking

/-- Every circle homeomorphism extends over the standard genus-two surface on
the external cuff while both parametrized self meridians remain fixed. -/
theorem exists_externalCuffReparam (e : Circle ≃ₜ Circle) :
    ∃ G : MarkedSurface ≃ₜ MarkedSurface,
      (∀ (i : Fin 2) w, G (markedCuff i.castSucc w) = markedCuff i.castSucc w) ∧
      ∀ w, G (markedCuff 2 w) = markedCuff 2 (e w) := by
  let sign (rev : Bool) : Circle ≃ₜ Circle := if rev then Homeomorph.inv Circle else Homeomorph.refl Circle
  obtain ⟨rev,he⟩ : ∃ rev, (QuotientGroup.mk e : AmbientMappingClassGroup Circle) = QuotientGroup.mk (sign rev) := by
    obtain h|h := Circle.eq_one_or_eq_mk_inv (QuotientGroup.mk e)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have hq : (QuotientGroup.mk (e / sign rev) : AmbientMappingClassGroup Circle) = 1 := by
    change QuotientGroup.mk' _ (e / sign rev) = 1
    rw [map_div]
    exact div_eq_one.mpr he
  obtain ⟨A,hA⟩ := mem_ambientIsotopicToIdSubgroup.mp ((QuotientGroup.eq_one_iff _).mp hq)
  obtain ⟨F,hF,hfix,-⟩ := exists_cuffStripReparam 2 A
  obtain ⟨R,hR,hr⟩ := exists_reverseSelfCuffs
  obtain ⟨L,hL,hLe⟩ : ∃ L : MarkedSurface ≃ₜ MarkedSurface,
      (∀ (i : Fin 2) w, L (markedCuff i.castSucc w) = markedCuff i.castSucc w) ∧
      ∀ w, L (markedCuff 2 w) = markedCuff 2 (sign rev w) := by
    cases rev
    · exact ⟨Homeomorph.refl _,fun _ _ ↦ rfl,fun _ ↦ rfl⟩
    · refine ⟨pantsConjugation.trans R,?_,fun w ↦ hr (w⁻¹,0)⟩
      intro i w
      change R (markedCuff i.castSucc w⁻¹) = _
      rw [hR,inv_inv]
  refine ⟨L.trans F,?_,?_⟩
  · intro i w
    refine (congrArg F (hL i w)).trans (hfix _ (cuffInclusion_notMem_cuffStrip ?_ (w,0)))
    fin_cases i <;> decide
  · intro w
    have ha : A.finalHomeomorph (sign rev w) = e ((sign rev).symm (sign rev w)) :=
      congrArg (fun q : Circle ≃ₜ Circle ↦ q (sign rev w)) hA
    exact (congrArg F (hLe w)).trans ((hF _).trans (congrArg _ (ha.trans (congrArg e ((sign rev).symm_apply_apply _)))))

end ExoticS4.KnotBar.StandardMarking

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
open DrilledTube SeparatingSlit CornerRounding CutPants StandardMarking OneHoleContour

/-- Every embedded parametrization of the prescribed external image occurs on
one global homeomorphism of the intrinsic boundary with both original self cuffs. -/
theorem exists_intrinsicMarking_withExternal (p : ℕ) (hp : Odd p) (n : ℤ)
    (f : C(Circle,(𝓡∂ 3).boundary (Bar p hp))) (hf : Function.Injective f)
    (hr : range f = smoothCuffSet p hp n) :
    ∃ H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp),
      (∀ (i : Fin 2) w, physicalBar p hp (H (markedCuff i.castSucc w)).val =
        (threeCuffs p hp n 1 i.castSucc w).val) ∧ ∀ w, H (markedCuff 2 w) = f w := by
  obtain ⟨H,hH,-⟩ := exists_strictIntrinsicCuffs p hp n 1
  let M := roundedCuffHomeomorph p hp n
  let D := (f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph.trans (.setCongr hr)
  let e := D.trans M.symm
  obtain ⟨G,hs,he⟩ := exists_externalCuffReparam e
  have hm (w : Circle) : H (markedCuff 2 w) = (M w).val := by
    apply Subtype.ext
    apply (physicalBar p hp).injective
    exact (hH 2 w).trans (roundedCuffHomeomorph_physical p hp n w).symm
  refine ⟨G.trans H,fun i w ↦ (congrArg (fun x ↦ physicalBar p hp (H x).val) (hs i w)).trans (hH _ w),?_⟩
  intro w
  exact (congrArg H (he w)).trans ((hm _).trans (congrArg Subtype.val (M.apply_symm_apply (D w))))

/-- The compact bar atlas used in the induced boundary chart instances. -/
local instance smoothBarCharts (p : ℕ) (hp : Odd p) : ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) :=
  barChartedSpace p hp
local instance smoothBarManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) :=
  barIsManifold p hp
local instance smoothBoundaryManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- A global compact genus-two comparison has the two given self meridians and a
smoothly embedded external parametrization realizing the preferred based commutator. -/
theorem exists_smoothCuffIntrinsicMarking (p : ℕ) (hp : Odd p) :
    ∃ (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
      (f : C(Circle,(𝓡∂ 3).boundary (Bar p hp)))
      (q : Path (endPantsOnBoundary p hp 0 (Or.inl rfl) (loop upperCut))
          (endPantsOnBoundary p hp 0 (Or.inl rfl) (loop upperCut))),
      (∀ (i : Fin 2) w, physicalBar p hp (H (markedCuff i.castSucc w)).val =
        (threeCuffs p hp longitudeWinding 1 i.castSucc w).val) ∧
      (∀ w, H (markedCuff 2 w) = f w) ∧ IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧
      (∀ t, (q t).val = physicalBar p hp (f (unitToCircle t)).val) ∧
      PathGroup.map (ContinuousMap.subtypeVal _) _
        (PathGroup.conjPath (perimeterAccess p hp) (pathClass q)) =
        ⁅endWord p hp 0 innerMeridianOne,
          (pathClass (peripheralLoop p hp (closingLoop longitudeWinding)))⁻¹⁆ := by
  obtain ⟨f,q,hf,hr,hq,hword⟩ := exists_smoothParam_preferred_commutator p hp
  obtain ⟨H,hs,he⟩ := exists_intrinsicMarking_withExternal p hp longitudeWinding f hf.isEmbedding.injective hr
  exact ⟨H,f,q,hs,he,hf,hq,hword⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas

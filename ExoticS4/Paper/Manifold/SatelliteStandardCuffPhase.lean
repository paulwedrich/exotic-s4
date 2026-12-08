import ExoticS4.Paper.Manifold.SatelliteStandardBoundary
import TauCeti.Topology.Homeomorph.Extend
import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Circle.Degree

/-!
# Straightening the perimeter phase on the whole compact standard surface

An angular isotopy extends through the compact unit strip of the exterior
cuff. It leaves the planar coordinates off that strip and both finite cuff
circles fixed. The original based perimeter then occurs with one of its two
ordinary angular directions, uniformly in the rounding time (X l.864–883).
-/

open Set Topology TauCeti
open scoped unitInterval ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.StandardMarking

/-- The compact unit strip in a named standard cuff cylinder. -/
def cuffStrip (r : Fin 3) : Set MarkedSurface :=
  cuffInclusion r '' ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1)

private def stripTime : C(ℝ, I) :=
  ⟨fun t ↦ ⟨1 - min |t| 1, by constructor <;> grind [abs_nonneg t]⟩, by fun_prop⟩

/-- An angular ambient isotopy on the middle circle extends to a homeomorphism
of the entire marked surface supported on its compact cuff strip. -/
theorem exists_cuffStripReparam (r : Fin 3) (A : AmbientIsotopy Circle) :
    ∃ G : MarkedSurface ≃ₜ MarkedSurface,
      (∀ w, G (markedCuff r w) = markedCuff r (A.finalHomeomorph w)) ∧
      (∀ x ∉ cuffStrip r, G x = x) ∧
      ∀ (w : Circle) (t : ℝ), 1 ≤ |t| → G (cuffInclusion r (w,t)) = cuffInclusion r (w,t) := by
  let R := A.reparamHomeomorph stripTime
  have hr (w : Circle) (t : ℝ) (ht : 1 ≤ |t|) : R (w,t) = (w,t) := by
    change (A.toContinuousMap (stripTime t,w),t) = _
    rw [show stripTime t = 0 from Subtype.ext (by simp [stripTime,min_eq_right ht]), A.map_zero_left]
  have hc : IsClosed (cuffStrip r) :=
    ((isCompact_univ.prod isCompact_Icc).image (isOpenEmbedding_cuffInclusion r).continuous).isClosed
  obtain ⟨G,hG,hfix⟩ := (isOpenEmbedding_cuffInclusion r).exists_homeomorph_extend R hc
    (image_subset_range ..) (fun ⟨w,t⟩ hx ↦ hr w t (by
      by_contra! h
      exact hx ⟨(w,t),⟨mem_univ _,(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩,rfl⟩))
  refine ⟨G,?_,hfix,fun w t ht ↦ (hG _).trans (congrArg _ (hr w t ht))⟩
  intro w
  change G (cuffInclusion r (w,0)) = _
  rw [hG]
  change cuffInclusion r (A.toContinuousMap (stripTime 0,w),0) = _
  rw [show stripTime 0 = 1 from Subtype.ext (by norm_num [stripTime])]
  rfl

/-- Another cuff cylinder misses the whole compact strip. -/
theorem cuffInclusion_notMem_cuffStrip {i j : Fin 3} (h : i ≠ j) (x : Circle × ℝ) :
    cuffInclusion i x ∉ cuffStrip j := by
  rintro ⟨y, -, he⟩
  exact h ((congrArg Sigma.fst (OpenGlue.inl_injective he)).symm)

end ExoticS4.KnotBar.StandardMarking

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit CornerRounding StandardMarking

/-- On the entire compact satellite boundary the two self meridians have inverse
angle and the external parametrization is exactly the preferred one or its
inverse. The normalized pants maps stay fixed off the exterior unit strip. -/
theorem exists_signedStandardBoundary (p : ℕ) (hp : Odd p) (n : ℤ) :
    ∃ (rev : Bool) (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ)), (∀ b, E b 0 = 0 ∧ E b 1 = 1) ∧
      ∀ s : I, ∃ H : MarkedSurface ≃ₜ boundaryFaces p hp,
        (∀ (i : Fin 2) (w : Circle), H (markedCuff i.castSucc w) = threeCuffs p hp n s i.castSucc w⁻¹) ∧
        (∀ w, H (markedCuff 2 w) = threeCuffs p hp n s 2 (if rev then w⁻¹ else w)) ∧
        (∀ (i : Fin 2) (z : planarPants), pantsInclusion i z ∉ cuffStrip 2 →
          H (pantsInclusion i z) = (normalizedChart p hp n s (decide (i=1)) (E (decide (i=1)))).symm z.val) ∧
        ∀ (w : Circle) (t : ℝ), 1 ≤ |t| → H (cuffInclusion 2 (w,t)) = polarCollar p hp n s (w,t) := by
  let e := perimeterPhase p hp n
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
  obtain ⟨G,hc,hfix,hends⟩ := exists_cuffStripReparam 2 A
  obtain ⟨E,hE,h⟩ := exists_standardBoundaryHomeomorph p hp n
  refine ⟨rev,E,hE,fun s ↦ ?_⟩
  obtain ⟨H,hp',hm,hext⟩ := h s
  refine ⟨G.trans H,?_,?_,fun i z hz ↦ (congrArg H (hfix _ hz)).trans (hp' i z),
    fun w t ht ↦ (congrArg H (hends w t ht)).trans (hext _)⟩
  · intro i w
    have hi : i.castSucc ≠ (2 : Fin 3) := by fin_cases i <;> decide
    have hfi : G (markedCuff i.castSucc w) = markedCuff i.castSucc w :=
      hfix _ (cuffInclusion_notMem_cuffStrip hi (w,0))
    change H (G (markedCuff i.castSucc w)) = _
    rw [hfi,hm]
    simp [modelCuffPhase,hi]
  · intro w
    change H (G (markedCuff 2 w)) = _
    have hphase (u : Circle) : modelCuffPhase p hp n 2 u = e.symm u := by
      simp [modelCuffPhase,e]
    have hAw : A.finalHomeomorph w = e ((sign rev).symm w) :=
      congrArg (fun q : Circle ≃ₜ Circle ↦ q w) hA
    rw [hc,hm,hphase,hAw,e.symm_apply_apply]
    cases rev <;> rfl

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

import ExoticS4.Paper.Manifold.SatelliteStandardPerimeter
import ExoticS4.Paper.Manifold.StandardPantsExchange
import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.GroupAction

/-!
# Exact central cuff parameters on the whole compact standard satellite surface

The exchange of the two ends of each handle reverses its central angular
parameter with a half-turn. An isotopy supported on each finite strip
cancels this half-turn while fixing the exterior cylinder (X l.652–656, 864–883).
-/

open Set Topology TauCeti
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.StandardMarking

private theorem exists_halfTurn (r : Fin 3) :
    ∃ G : MarkedSurface ≃ₜ MarkedSurface, (∀ w, G (markedCuff r w) = markedCuff r (-w)) ∧
      ∀ (j : Fin 3), j ≠ r → ∀ x, G (cuffInclusion j x) = cuffInclusion j x := by
  let γ := PathConnectedSpace.somePath (1:Circle) (-1)
  let A : AmbientIsotopy Circle := AmbientIsotopy.ofPath γ
  obtain ⟨G,hG,hfix,-⟩ := exists_cuffStripReparam r A
  refine ⟨G,fun w ↦ (hG _).trans (congrArg _ ?_),fun j hj x ↦ hfix _ (cuffInclusion_notMem_cuffStrip hj x)⟩
  rw [show A.finalHomeomorph = Homeomorph.smul (-1:Circle) from AmbientIsotopy.finalHomeomorph_ofPath γ]
  change (-1:Circle) * w = -w
  simp

/-- Reverse both self cuff angles while fixing the whole exterior cylinder. -/
theorem exists_reverseSelfCuffs :
    ∃ G : MarkedSurface ≃ₜ MarkedSurface,
      (∀ (i : Fin 2) (w : Circle), G (markedCuff i.castSucc w) = markedCuff i.castSucc w⁻¹) ∧
      ∀ x, G (cuffInclusion 2 x) = cuffInclusion 2 x := by
  obtain ⟨F,hF,hFfix⟩ := exists_halfTurn 0
  obtain ⟨G,hG,hGfix⟩ := exists_halfTurn 1
  refine ⟨(pantsExchange.trans F).trans G,?_,?_⟩
  · intro i w
    change G (F (pantsExchange (cuffInclusion i.castSucc (w,0)))) = _
    rw [pantsExchange_self,neg_zero]
    fin_cases i
    · change G (F (markedCuff 0 (-w⁻¹))) = _
      rw [hF,neg_neg]
      exact hGfix 0 (by decide) _
    · change G (F (cuffInclusion 1 (-w⁻¹,0))) = _
      rw [hFfix 1 (by decide)]
      exact (hG (-w⁻¹)).trans (by rw [neg_neg]; rfl)
  · intro x
    change G (F (pantsExchange (cuffInclusion 2 x))) = _
    rw [pantsExchange_external,hFfix 2 (by decide),hGfix 2 (by decide)]

end ExoticS4.KnotBar.StandardMarking

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit CornerRounding StandardMarking

/-- A single homeomorphism of the whole compact genus-two surface realizes all
three original physical cuff parametrizations pointwise. Its external cuff has
the preferred four-edge traversal, with its original orientation and basepoint. -/
theorem exists_strictStandardCuffs (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) :
    ∃ H : MarkedSurface ≃ₜ boundaryFaces p hp,
      (∀ (r : Fin 3) (w : Circle), H (markedCuff r w) = threeCuffs p hp n s r w) ∧
      ∀ t : I, H (markedCuff 2 (TauCeti.unitToCircle t)) = roundedPerimeter p hp n s t := by
  obtain ⟨rev,h⟩ := exists_standardPreferredPerimeter p hp n
  obtain ⟨H,hs,he,hp'⟩ := h s
  obtain ⟨G,hG,hGe⟩ := exists_reverseSelfCuffs
  cases rev
  · refine ⟨H,?_,hp'⟩
    intro r w
    fin_cases r
    · exact hs 0 w
    · exact hs 1 w
    · exact he w
  · refine ⟨G.trans H,?_,?_⟩
    · intro r w
      have hself (i : Fin 2) : H (G (markedCuff i.castSucc w)) = threeCuffs p hp n s i.castSucc w := by
        rw [hG,hs]
        simp
      fin_cases r
      · exact hself 0
      · exact hself 1
      · exact (congrArg H (hGe (w,0))).trans (he w)
    · intro t
      exact (congrArg H (hGe (_,0))).trans (hp' t)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

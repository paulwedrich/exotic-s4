import ExoticS4.Paper.Manifold.SatelliteStandardCuffPhase
import ExoticS4.Paper.Manifold.StandardPantsConjugation

/-!
# The preferred four-edge traversal on the compact standard satellite surface

Reflecting all three standard cuff angles simultaneously fixes the orientation
of the external parametrization. The two self meridians retain a common
explicit sign, independent of the rounding time (X l.864–883).
-/

open Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit CornerRounding StandardMarking

/-- A homeomorphism of the entire compact standard surface onto the physical
satellite boundary sends its external circle exactly to the original based
rounded traversal, for every winding and every rounding time. -/
theorem exists_standardPreferredPerimeter (p : ℕ) (hp : Odd p) (n : ℤ) :
    ∃ invSelf : Bool, ∀ s : I, ∃ H : MarkedSurface ≃ₜ boundaryFaces p hp,
      (∀ (i : Fin 2) (w : Circle), H (markedCuff i.castSucc w) =
        threeCuffs p hp n s i.castSucc (if invSelf then w⁻¹ else w)) ∧
      (∀ w, H (markedCuff 2 w) = threeCuffs p hp n s 2 w) ∧
      ∀ t : I, H (markedCuff 2 (TauCeti.unitToCircle t)) = roundedPerimeter p hp n s t := by
  obtain ⟨rev, E, -, h⟩ := exists_signedStandardBoundary p hp n
  refine ⟨!rev,fun s ↦ ?_⟩
  obtain ⟨H,hs,he,-⟩ := h s
  suffices hh : ∃ F : MarkedSurface ≃ₜ boundaryFaces p hp,
      (∀ (i : Fin 2) (w : Circle), F (markedCuff i.castSucc w) =
        threeCuffs p hp n s i.castSucc (if !rev then w⁻¹ else w)) ∧
      ∀ w, F (markedCuff 2 w) = threeCuffs p hp n s 2 w by
    obtain ⟨F,hf,hc⟩ := hh
    exact ⟨F,hf,hc,fun t ↦ (hc _).trans (Subtype.ext (roundedCuff_unitToCircle p hp n s t))⟩
  cases rev
  · exact ⟨H,hs,he⟩
  · refine ⟨pantsConjugation.trans H,?_,?_⟩
    · intro i w
      change H (markedCuff i.castSucc w⁻¹) = _
      simpa using hs i w⁻¹
    · intro w
      change H (markedCuff 2 w⁻¹) = _
      simpa using he w⁻¹

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

import ExoticS4.Paper.Manifold.SatelliteIntrinsicBoundary
import ExoticS4.Paper.Manifold.SatelliteBoundaryReturn

/-!
# The physical surface of the drilled satellite bar

Drilling carries the intrinsic boundary to the marked surface supporting the
preferred return and physical self meridians.
-/

open TauCeti Set
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas

/-- Under the drilling homeomorphism the intrinsic boundary is exactly the
physical marked surface carrying the preferred return and the two self cuffs. -/
theorem physicalBar_image_boundary (p : ℕ) (hp : Odd p) :
    DrilledTube.physicalBar p hp '' (𝓡∂ 3).boundary (Bar p hp) = DrilledTube.boundaryFaces p hp := by
  rw [boundary_eq_boundarySurface]
  rfl

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas

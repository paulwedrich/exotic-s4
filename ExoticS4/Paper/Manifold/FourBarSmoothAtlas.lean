import ExoticS4.Paper.Manifold.TaperedCableAtlas
import ExoticS4.Paper.Manifold.FourBarAttachment

/-!
# The four-bar smooth atlas

The changes of charts for the tapered cable remain smooth in the open copy
of the original core after bars 12 and 45. The marked bar-03 pair then gives
the last smooth attachment (X l.619–658).
-/

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

noncomputable section

open BarPantsCollar BarAttachment BarFourModel

private theorem inverse_chart_smooth {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace Four M] [ChartedSpace Four N] [Nonempty M] {f : M → N}
    (ho : IsOpenEmbedding f) (hf : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f) :
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (ho.toOpenPartialHomeomorph f).symm
      (ho.toOpenPartialHomeomorph f).target := by
  rintro _ ⟨x, -, rfl⟩
  apply (OpenGlue.contMDiffAt_of_comp_isLocalDiffeomorphAt (hf x) ?_).contMDiffWithinAt
  exact contMDiffAt_id.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ ho.toOpenPartialHomeomorph_left_inv)

namespace CableHandleAttachment

variable (H K : KnotBarPiece) (a b c d : Fin 2 → ℤ)

local notation "X" => TwoHandleBarsSpace H K a b c d
local notation "ι" => twoHandleCoreMap H K a b c d
local notation "e" => attachment H K a b c d CableBar.taperedEndCollars

/-- The actual inclusion of the filled core through both handle-bar gluings is locally smooth
with smooth inverse. -/
theorem twoHandleCore_isLocalDiffeomorph :
    letI := coreChartedSpace
    letI := twoHandleBarsChartedSpace H K a b c d
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ι := by
  let _ := coreChartedSpace
  let _ := coreIsManifold
  let _ : ChartedSpace Four (OpenGlue (BarAttachment.attachment barTwelveSeamPair H a b)) :=
    oChartedSpace barTwelveSeamPair H a b
  have : IsManifold (𝓡 4) ∞ (OpenGlue (BarAttachment.attachment barTwelveSeamPair H a b)) :=
    barTwelveSpace_isManifold H a b
  let _ := oChartedSpace barTwelveSeamPair H a b
  have := barTwelveSpace_isManifold H a b
  let _ : ChartedSpace Four (OpenGlue (BarAttachment.attachment
      (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H a b) K c d)) :=
    twoHandleBarsChartedSpace H K a b c d
  have h := core_seam_smooth _ barTwelveSeamPair_smooth
  have h' := core_seam_symm_smooth _ barTwelveSeamPair_symm_smooth
  intro x
  exact (isLocalDiffeomorph_core barTwelveSeamPair H a b h h' x).comp (hg :=
    isLocalDiffeomorph_core _ K c d
      (barFortyFiveSeamPair.liftToAttachment_smooth barTwelveSeamPair H a b h h'
        (core_seam_smooth _ barFortyFiveSeamPair_smooth))
      (barFortyFiveSeamPair.liftToAttachment_symm_smooth barTwelveSeamPair H a b h h'
        (core_seam_symm_smooth _ barFortyFiveSeamPair_symm_smooth)) _)

/-- The lifted tapered gluing on the two-handle space has smooth transitions both ways. -/
theorem tapered_attachment_smooth :
    letI := twoHandleBarsChartedSpace H K a b c d
    letI := CableBar.cylinderChartedSpace
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ e (e).source ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (e).symm (e).target := by
  let _ := coreChartedSpace
  let _ := twoHandleBarsChartedSpace H K a b c d
  let _ := CableBar.cylinderChartedSpace
  have h := twoHandleCore_isLocalDiffeomorph H K a b c d
  have ho : IsOpenEmbedding ι :=
    (BarAttachment.isOpenEmbedding_core _ K c d).comp (BarAttachment.isOpenEmbedding_core _ H a b)
  exact ⟨CableBar.taperedAttachment_four_smooth.1.comp'
      (inverse_chart_smooth ho h),
    h.contMDiff.contMDiffOn.comp' CableBar.taperedAttachment_four_smooth.2⟩

/-- The atlas after the two handle bars and the tapered cable. -/
@[instance_reducible] def taperedChartedSpace : ChartedSpace Four (OpenGlue e) :=
  letI := twoHandleBarsChartedSpace H K a b c d
  letI := CableBar.cylinderChartedSpace
  OpenGlue.chartedSpace e

/-- The tapered attachment to the two-handle space is a smooth four-manifold. -/
theorem taperedIsManifold :
    letI := taperedChartedSpace H K a b c d
    IsManifold (𝓡 4) ∞ (OpenGlue e) :=
  letI := twoHandleBarsChartedSpace H K a b c d
  letI := twoHandleBarsSpace_isManifold H K a b c d
  letI := CableBar.cylinderChartedSpace
  letI := CableBar.cylinderIsManifold
  OpenGlue.isManifold (tapered_attachment_smooth H K a b c d).1
    (tapered_attachment_smooth H K a b c d).2

/-- The original core embeds locally diffeomorphically after all three gluings. -/
theorem tapered_core_isLocalDiffeomorph :
    letI := coreChartedSpace
    letI := taperedChartedSpace H K a b c d
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (coreMap H K a b c d CableBar.taperedEndCollars) := by
  let _ := coreChartedSpace
  let _ := twoHandleBarsChartedSpace H K a b c d
  let _ := twoHandleBarsSpace_isManifold H K a b c d
  let _ := CableBar.cylinderChartedSpace
  let _ := CableBar.cylinderIsManifold
  let _ := taperedChartedSpace H K a b c d
  have hs := tapered_attachment_smooth H K a b c d
  intro x
  exact (twoHandleCore_isLocalDiffeomorph H K a b c d x).comp (hg :=
    OpenGlue.isLocalDiffeomorph_inl hs.1 hs.2 _)

end CableHandleAttachment

namespace FourBarAttachment

open ProductBar

variable (H K : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)
local notation "S" => seamPair H a b c d

/-- The actual successive gluing carries the four-dimensional open-gluing atlas. -/
@[instance_reducible] def chartedSpace : ChartedSpace Four (Space H K a b c d i j) :=
  letI := CableHandleAttachment.taperedChartedSpace H roundedProductBarPiece a b c d
  BarFourModel.chartedSpace S K i j

/-- After attaching the marked bar 03, the entire four-bar exterior has smooth transitions. -/
theorem isManifold :
    letI := chartedSpace H K a b c d i j
    IsManifold (𝓡 4) ∞ (Space H K a b c d i j) := by
  let _ := coreChartedSpace
  let _ := CableHandleAttachment.taperedChartedSpace H roundedProductBarPiece a b c d
  let _ := CableHandleAttachment.taperedIsManifold H roundedProductBarPiece a b c d
  have h := CableHandleAttachment.tapered_core_isLocalDiffeomorph H roundedProductBarPiece a b c d
  apply BarFourModel.isManifold S K i j
  · exact h.contMDiff.comp (core_seam_smooth _ barZeroThreeMarkedSeamPair_smooth)
  · apply (core_seam_symm_smooth _ barZeroThreeMarkedSeamPair_symm_smooth).comp'
    exact inverse_chart_smooth _ h

end FourBarAttachment

end

end ExoticS4.KnotBar

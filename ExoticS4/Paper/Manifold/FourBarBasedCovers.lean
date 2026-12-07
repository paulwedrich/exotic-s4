import ExoticS4.Lib.HomotopySphere.VanKampen.Functoriality
import ExoticS4.Paper.Manifold.AttachmentOverlapComponents
import ExoticS4.Paper.Manifold.FourBarAttachment

/-!
# Based covers of the successive bar attachments

Each two-component overlap, together with its paths from the center
basepoint, is carried by the original core O. This identifies the overlap
loops on the center side before each new stable letter is adjoined
(X l.718–732, 816–855).
-/

set_option autoImplicit false

noncomputable section

open Set Topology
open OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.FourBarAttachment

open BarPantsCollar BarAttachment ProductBar

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- A two-component attachment with its overlap regions and approaches
supported in a common copy of O. -/
structure CoreBasedCover (e : OpenPartialHomeomorph M N) (ι : C(OSpace, M)) where
  /-- The core inclusion is an open embedding. -/
  coreOpen : IsOpenEmbedding ι
  /-- The actual two regions in the receiving space. -/
  overlaps : OpenGlue.OverlapComponents e (Fin 2)
  /-- Each overlap stays inside the copy of the original core. -/
  supported : ∀ i, overlaps.regions i ⊆ range ι
  /-- The chosen overlap markings, in the coordinates of the original core. -/
  point : Fin 2 → OSpace
  /-- The markings belong to their respective overlap regions. -/
  point_mem : ∀ i, ι (point i) ∈ overlaps.regions i
  /-- The basepoint of the side piece. -/
  sidePoint : N
  /-- Basing paths in the side piece. -/
  rightPath : ∀ i, Path sidePoint (e (ι (point i)))
  /-- The receiving space is path connected. -/
  connectedLeft : PathConnectedSpace M
  /-- The side piece is path connected. -/
  connectedRight : PathConnectedSpace N

namespace CoreBasedCover

variable {e : OpenPartialHomeomorph M N} {ι : C(OSpace, M)}

/-- Lift the overlap back to its original core coordinates. -/
def overlapInCore (C : CoreBasedCover e ι) (i : Fin 2) : C(C.overlaps.regions i, OSpace) :=
  let chart := C.coreOpen.toOpenPartialHomeomorph ι
  ⟨fun z ↦ chart.symm z, chart.symm.continuousOn.comp_continuous continuous_subtypeVal
    (fun z ↦ by
      simpa only [chart, OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
        using C.supported i z.property)⟩

/-- The factorization transports the entire overlap, with its native topology. -/
@[simp] theorem core_comp_overlapInCore (C : CoreBasedCover e ι) (i : Fin 2) :
    ι.comp (C.overlapInCore i) = ContinuousMap.subtypeVal (C.overlaps.regions i) :=
  ContinuousMap.ext fun z ↦ (C.coreOpen.toOpenPartialHomeomorph ι).right_inv (by
    simpa only [IsOpenEmbedding.toOpenPartialHomeomorph_target] using C.supported i z.property)

/-- The chosen marking lifts back to its original core point. -/
@[simp] theorem overlapInCore_point (C : CoreBasedCover e ι) (i : Fin 2) :
    C.overlapInCore i ⟨ι (C.point i), C.point_mem i⟩ = C.point i :=
  C.coreOpen.toOpenPartialHomeomorph_left_inv

/-- Approach the overlap point along a path in O. -/
def corePath (C : CoreBasedCover e ι) (i : Fin 2) : Path oBase (C.point i) :=
  PathConnectedSpace.somePath _ _

/-- A based overlap loop in the receiving space already comes from a based
loop in O, through the chosen approach path. -/
theorem map_overlap_factors (C : CoreBasedCover e ι) (i : Fin 2) :
    (mapLoops ι oBase).comp
      (mapBasedLoops (C.overlapInCore i)
        (Path.Homotopic.Quotient.mk ((C.corePath i).cast rfl (C.overlapInCore_point i)))) =
      mapBasedLoops (ContinuousMap.subtypeVal (C.overlaps.regions i))
        (Path.Homotopic.Quotient.mk ((C.corePath i).map ι.continuous)) := by
  rw [mapLoops_comp_based]
  apply mapBasedLoops_congr _ _ (C.core_comp_overlapInCore i)
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))

/-- The based star cover in the actual gluing, with the first overlap preferred. -/
def starCover (C : CoreBasedCover e ι) : StarCover Unit (Fin 2) (OpenGlue e) := by
  let : PathConnectedSpace M := C.connectedLeft
  let : PathConnectedSpace N := C.connectedRight
  exact OpenGlue.starCover C.overlaps (ι oBase) C.sidePoint
    (fun i ↦ ⟨ι (C.point i), C.point_mem i⟩) 0 (fun i ↦ (C.corePath i).map ι.continuous) C.rightPath

/-- The center basepoint is the original core basepoint transported through the attachment. -/
@[simp] theorem starCover_basepoint (C : CoreBasedCover e ι) :
    C.starCover.basepoint = OpenGlue.inl e (ι oBase) := rfl

/-- The chosen connecting paths keep the approach in the original core. -/
theorem starCover_connectingPath (C : CoreBasedCover e ι) (i : Fin 2) :
    C.starCover.connectingPath () i =
      Path.Homotopic.Quotient.mk ((((C.corePath i).map ι.continuous).map OpenGlue.continuous_inl).trans
        (((C.rightPath i).map OpenGlue.continuous_inr).cast rfl
          (OpenGlue.inl_eq_inr (C.overlaps.region_subset_source i (C.point_mem i)))).symm) := rfl

end CoreBasedCover

/-- A knot-bar attachment whose collar chart is carried by the common core
has a based cover with these core markings. -/
def knotBarBasedCover [PathConnectedSpace M] (ι : C(OSpace, M)) (hι : IsOpenEmbedding ι)
    (T : SeamPair OSpace) (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (hS : ∀ i p, seamInCore S i p = ι (seamInCore T i p)) :
    CoreBasedCover (attachment S H a b) ι where
  coreOpen := hι
  overlaps := BarAttachment.overlapComponents S H a b
  supported := by
    intro i q hq
    change q ∈ range (seamInCore S i) at hq
    obtain ⟨p, rfl⟩ := hq
    exact ⟨seamInCore T i p, (hS i p).symm⟩
  point i := seamInCore T i markingParameter
  point_mem i := by
    change ι (seamInCore T i markingParameter) ∈ range (seamInCore S i)
    rw [← hS]
    exact mem_range_self _
  sidePoint := H.barBasepoint
  rightPath i := by
    let : PathConnectedSpace H.Bar := barPathConnected H
    exact PathConnectedSpace.somePath _ _
  connectedLeft := inferInstance
  connectedRight := barPathConnected H

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)

/-- The first based cover, on the actual bar-12 attachment. -/
def barTwelveBasedCover :
    CoreBasedCover (attachment barTwelveSeamPair H₁₂ a₁₂ b₁₂) (ContinuousMap.id OSpace) :=
  knotBarBasedCover _ IsOpenEmbedding.id barTwelveSeamPair barTwelveSeamPair H₁₂ a₁₂ b₁₂ (fun _ _ ↦ rfl)

/-- The second based cover, on the actual rounded bar-45 attachment. -/
def barFortyFiveBasedCover :
    CoreBasedCover
      (attachment (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
        roundedProductBarPiece a₄₅ b₄₅)
      (BarAttachment.coreMap barTwelveSeamPair H₁₂ a₁₂ b₁₂) := by
  let : PathConnectedSpace (BarTwelveSpace H₁₂ a₁₂ b₁₂) :=
    (barTwelveBasedCover H₁₂ a₁₂ b₁₂).starCover.connected
  exact knotBarBasedCover _ (BarAttachment.isOpenEmbedding_core _ H₁₂ a₁₂ b₁₂) barFortyFiveSeamPair _ roundedProductBarPiece a₄₅ b₄₅ (fun _ _ ↦ rfl)

local notation "receivingCore" => twoHandleCoreMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
local notation "cableAttachment" =>
  CableHandleAttachment.attachment H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ CableBar.taperedEndCollars

private theorem receivingCore_open : IsOpenEmbedding receivingCore :=
  (BarAttachment.isOpenEmbedding_core _ roundedProductBarPiece a₄₅ b₄₅).comp
    (BarAttachment.isOpenEmbedding_core _ H₁₂ a₁₂ b₁₂)

private def cableOverlapComponents : OpenGlue.OverlapComponents cableAttachment (Fin 2) :=
  let R := CableBar.overlapComponents CableBar.taperedEndCollars
  let h := receivingCore_open H₁₂ a₁₂ b₁₂ a₄₅ b₄₅
  { regions := fun i ↦ receivingCore '' R.regions i
    union_eq_source := by
      rw [← image_iUnion, R.union_eq_source, CableHandleAttachment.attachment_source]
    disjoint := fun _ _ hij ↦ Set.disjoint_image_of_injective h.injective (R.disjoint hij)
    isOpen := fun i ↦ h.isOpenMap _ (R.isOpen i)
    isPathConnected := fun i ↦ (R.isPathConnected i).image (receivingCore).continuous }

/-- The tapered cable cover in the successive model. Its side paths hold the
section coordinate fixed between the two ends of the cylinder. -/
def cableBasedCover (p : CableBar.Section × CableBar.Band) :
    CoreBasedCover cableAttachment receivingCore := by
  let L := CableBar.taperedEndCollars
  let h := receivingCore_open H₁₂ a₁₂ b₁₂ a₄₅ b₄₅
  have he (z : OSpace) : cableAttachment (receivingCore z) = CableBar.attachment L z :=
    congrArg (CableBar.attachment L) h.toOpenPartialHomeomorph_left_inv
  refine
    { coreOpen := h
      overlaps := cableOverlapComponents H₁₂ a₁₂ b₁₂ a₄₅ b₄₅
      supported := fun _ ↦ image_subset_range _ _
      point := fun i ↦ CableBar.endInCore L i p
      point_mem := fun _ ↦ mem_image_of_mem _ (mem_range_self p)
      sidePoint := CableBar.leftEnd p
      rightPath := ?_
      connectedLeft := (barFortyFiveBasedCover H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).starCover.connected
      connectedRight := ?_ }
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (Path.refl (CableBar.leftEnd p)).cast rfl
        ((he (L.left p)).trans (CableBar.attachment_left L p))
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact (CableBar.across p.1 (CableBar.leftEnd p).2 (CableBar.rightEnd p).2).cast rfl
        ((he (L.right p)).trans (CableBar.attachment_right L p))
  · let : PathConnectedSpace CableBar.Section := CableBar.section_pathConnected
    let : PathConnectedSpace CableBar.Height := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (-2 : ℝ) 2).isPathConnected ⟨0, by norm_num⟩)
    infer_instance

/-- The last based cover, on the actual marked bar-03 attachment. -/
def barZeroThreeBasedCover (p : CableBar.Section × CableBar.Band) :
    CoreBasedCover (attachment (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃)
      (CableHandleAttachment.coreMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ CableBar.taperedEndCollars) := by
  let : PathConnectedSpace
      (CableHandleAttachment.Space H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ CableBar.taperedEndCollars) :=
    (cableBasedCover H₁₂ a₁₂ b₁₂ a₄₅ b₄₅ p).starCover.connected
  exact knotBarBasedCover _ (OpenGlue.isOpenEmbedding_inl.comp (receivingCore_open H₁₂ a₁₂ b₁₂ a₄₅ b₄₅))
    barZeroThreeMarkedSeamPair _ H₀₃ a₀₃ b₀₃ (fun _ _ ↦ rfl)

end ExoticS4.KnotBar.FourBarAttachment

import ExoticS4.Paper.Manifold.FourBarPolygonWords
import ExoticS4.Paper.Manifold.OpenGlueCrossingMarking

/-!
# Reading polygon crossings in the sequential four-bar group

The two components in each actual attachment have paths to the common
basepoint made in O. After the core and the right-piece loops disappear,
a crossing reads the product of its entering and inverse exiting cover
letters. This compares the specified native paths of a directed polygon
passage with its Table 2 word (X l.844–855).
-/

set_option autoImplicit false

noncomputable section

open Set Topology
open OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.FourBarAttachment

open BarAttachment ProductBar

private def crossingWord {G : Type*} [Group G] (t : G) (i k : Fin 2) : G :=
  (if i = 0 then 1 else t⁻¹) * (if k = 0 then 1 else t⁻¹)⁻¹

namespace CoreBasedCover

variable {M N Y : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Y]
  {e : OpenPartialHomeomorph M N} {ι : C(OSpace, M)}

/-- In a based bar attachment, a crossing has two endpoints in the native
overlap regions, two approaches in O, and a path in the actual right piece. -/
structure Crossing (C : CoreBasedCover e ι) (i k : Fin 2) where
  /-- The point where the directed passage enters the right piece. -/
  source : C.overlaps.regions i
  /-- The point where the passage exits the right piece. -/
  target : C.overlaps.regions k
  /-- The approach to the entering point, expressed in original core coordinates. -/
  approach : Path oBase (C.overlapInCore i source)
  /-- The approach to the exiting point, traversed in reverse after the passage. -/
  returnTail : Path oBase (C.overlapInCore k target)
  /-- The actual path through the bar or cable cylinder. -/
  through : Path (e source.val) (e target.val)

private theorem overlap_factor (C : CoreBasedCover e ι) (i : Fin 2) (u : C.overlaps.regions i) :
    ι (C.overlapInCore i u) = u.val :=
  DFunLike.congr_fun (C.core_comp_overlapInCore i) u

/-- The based loop of a native crossing in its actual gluing. -/
def Crossing.loop {C : CoreBasedCover e ι} {i k : Fin 2} (d : Crossing C i k) :
    Loops (OpenGlue e) (C.nextCore oBase) :=
  OpenGlue.crossingLoop C.overlaps d.source d.target
    (OpenGlue.coreApproach ι (overlap_factor C i d.source) d.approach) d.through
    (OpenGlue.coreApproach ι (overlap_factor C k d.target) d.returnTail)

private theorem Crossing.read {C : CoreBasedCover e ι} {i k : Fin 2} (d : Crossing C i k)
    (f : C(OpenGlue e, Y)) (hc : PathGroup.map (f.comp C.nextCore) oBase = 1)
    (hr : PathGroup.map (f.comp ⟨OpenGlue.inr e, OpenGlue.continuous_inr⟩) C.sidePoint = 1) :
    mapLoops f (C.nextCore oBase) d.loop =
      crossingWord ((mapLoops f (C.nextCore oBase) C.stableLetter)⁻¹) i k := by
  let : PathConnectedSpace M := C.connectedLeft
  let : PathConnectedSpace N := C.connectedRight
  let mark (j : Fin 2) : C.overlaps.regions j := ⟨ι (C.point j), C.point_mem j⟩
  let ψ := mapLoops f (C.nextCore oBase)
  have hmark (j : Fin 2) : ∃ t : Path oBase (C.overlapInCore j (mark j)),
      OpenGlue.coreApproach ι (overlap_factor C j (mark j)) t = (C.corePath j).map ι.continuous :=
    ⟨(C.corePath j).cast rfl (C.overlapInCore_point j), Path.ext (funext fun _ ↦ rfl)⟩
  have hcore : ψ.comp (mapLoops C.nextCore oBase) = 1 :=
    (mapLoops_comp C.nextCore f oBase).symm.trans ((mapLoops_eq_pathGroupMap _ _).trans hc)
  have hright : ψ.comp (OpenGlue.rightLoops e (C.starCover.connectingPath () 0)) = 1 :=
    comp_rightLoops_eq_one _ f hr
  have hread :
      ψ d.loop = ψ (C.starCover.stableLetter () i) * (ψ (C.starCover.stableLetter () k))⁻¹ :=
    OpenGlue.crossingLoop_read_of_core C.overlaps C.sidePoint mark 0 C.rightPath
      ι oBase C.overlapInCore (overlap_factor C) (fun j ↦ (C.corePath j).map ι.continuous)
      hmark ψ hcore hright d.source d.target d.approach d.through d.returnTail
  have hletter (j : Fin 2) : ψ (C.starCover.stableLetter () j) = if j = 0 then 1 else ψ C.stableLetter := by
    fin_cases j
    · change ψ (C.starCover.stableLetter () C.starCover.preferred) = _
      rw [C.starCover.stableLetter_preferred]
      exact ψ.map_one
    · rfl
  rw [hread, hletter i, hletter k]
  simp only [crossingWord, inv_inv, ψ]

end CoreBasedCover


variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)
  (p : CableBar.Section × CableBar.Band)

local notation "Y" => Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "C₁" => barTwelveBasedCover H₁₂ a₁₂ b₁₂
local notation "C₂" => barFortyFiveBasedCover H₁₂ a₁₂ b₁₂ a₄₅ b₄₅
local notation "C₃" => cableBasedCover H₁₂ a₁₂ b₁₂ a₄₅ b₄₅ p
local notation "C₄" => barZeroThreeBasedCover H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
local notation "f₃" => threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "A" => CableHandleAttachment.handlesMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ CableBar.taperedEndCollars
local notation "I₂" =>
  BarAttachment.coreMap (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
    roundedProductBarPiece a₄₅ b₄₅
local notation "f₂" => ContinuousMap.comp f₃ A
local notation "f₁" => ContinuousMap.comp f₂ I₂
local notation "letters" => basedStableLetters H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
local notation "readBar" => paperStableLetter H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p

/-- A directed crossing through the indicated bar of the actual four-bar space.
Local indices 0 and 1 designate the lower and higher seams. -/
def BarCrossing (b : Pi1.Bar) (i k : Fin 2) : Type :=
  match b with
  | .b03 => (C₄).Crossing i k
  | .b12 => (C₁).Crossing i k
  | .b45 => (C₂).Crossing i k
  | .b67 => (C₃).Crossing i k

/-- Carry a native crossing through the remaining open attachments. -/
def barCrossingValue (b : Pi1.Bar) {i k : Fin 2}
    (d : BarCrossing H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p b i k) : Loops Y (j oBase) := by
  cases b
  · exact (d : (C₄).Crossing i k).loop
  · exact mapLoops f₁ ((C₁).nextCore oBase) (d : (C₁).Crossing i k).loop
  · exact mapLoops f₂ ((C₂).nextCore oBase) (d : (C₂).Crossing i k).loop
  · exact mapLoops f₃ ((C₃).nextCore oBase) (d : (C₃).Crossing i k).loop

private theorem stable_twelve :
    mapLoops f₁ ((C₁).nextCore oBase) (C₁).stableLetter = letters 0 := by
  erw [mapLoops_comp I₂ f₂, mapLoops_comp A f₃]
  rfl

private theorem stable_fortyFive :
    mapLoops f₂ ((C₂).nextCore oBase) (C₂).stableLetter = letters 1 := by
  erw [mapLoops_comp A f₃]
  rfl

variable (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0)

include h₁₂ h₄₅ h₀₃ in
private theorem barCrossingValue_read (b : Pi1.Bar) {i k : Fin 2}
    (d : BarCrossing H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p b i k) :
    barCrossingValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p b d = crossingWord (readBar b) i k := by
  have hc := map_core_eq_one H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃
  cases b
  · have hh := CoreBasedCover.Crossing.read (d : (C₄).Crossing i k) (ContinuousMap.id Y) hc
      (map_finalBar_eq_one H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃ _)
    have hid : mapLoops (ContinuousMap.id Y) ((C₄).nextCore oBase) = MonoidHom.id _ :=
      (mapLoops_eq_pathGroupMap _ _).trans (PathGroup.map_id _)
    erw [hid] at hh
    exact hh
  · exact (CoreBasedCover.Crossing.read (d : (C₁).Crossing i k) f₁ hc
      (map_barTwelve_eq_one H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃ _)).trans
        (congrArg (fun t ↦ crossingWord t i k) (congrArg Inv.inv (stable_twelve H₁₂ H₀₃ _ _ _ _ _ _ p)))
  · exact (CoreBasedCover.Crossing.read (d : (C₂).Crossing i k) f₂ hc
      (map_barFortyFive_eq_one H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃ _)).trans
        (congrArg (fun t ↦ crossingWord t i k) (congrArg Inv.inv (stable_fortyFive H₁₂ H₀₃ _ _ _ _ _ _ p)))
  · exact CoreBasedCover.Crossing.read (d : (C₃).Crossing i k) f₃ hc
      (map_cylinder_eq_one H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃ _)


private def lowerSeam : Pi1.Bar → Fin 8
  | .b03 => 0
  | .b12 => 1
  | .b45 => 4
  | .b67 => 6

/-- The entering and exiting components for a strip traversed in the given direction. -/
def stripSides (m : Fin 11) (forward : Bool) : Fin 2 × Fin 2 :=
  let d := barMatch m.castSucc
  let i : Fin 2 := if d.firstSeam = lowerSeam (stripBar m) then 0 else 1
  let k : Fin 2 := if d.secondSeam = lowerSeam (stripBar m) then 0 else 1
  if forward then (i, k) else (k, i)

private theorem strip_word (m : Fin 11) (forward : Bool) :
    crossingWord (FreeGroup.of (stripBar m)) (stripSides m forward).1 (stripSides m forward).2 =
      (PolygonPassage.strip m forward).word := by
  fin_cases m <;> cases forward <;> simp [crossingWord, stripSides, lowerSeam, PolygonPassage.word, stripBar, barMatch]

/-- Native paths specifying the directed strip traversals and midpoint changes
of the polygon circuits. Comparing their concatenations to the framed
normal circles requires the cap collars. -/
structure PolygonPaths where
  /-- A strip passes through its actual bar at the two components of Table 2. -/
  strip : ∀ (m : Fin 11) (forward : Bool),
    BarCrossing H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p (stripBar m)
      (stripSides m forward).1 (stripSides m forward).2
  /-- A midpoint change stays in the original core. -/
  midpoint : Fin 2 → Path oBase oBase

variable {H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p}

variable (paths : PolygonPaths H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p)

/-- The class of a specified native passage in the actual four-bar space. -/
def PolygonPaths.passageLoop : PolygonPassage → Loops Y (j oBase)
  | .strip m forward =>
    barCrossingValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p (stripBar m) (paths.strip m forward)
  | .midpoint i => mapLoops j oBase (pathClass (paths.midpoint i))

include h₁₂ h₄₅ h₀₃ in
/-- Each directed native passage has the prescribed word in the actual
four-bar group, including same-component strips and midpoint changes. -/
theorem PolygonPaths.passageLoop_eq_word (passage : PolygonPassage) :
    paths.passageLoop passage = polygonPassageValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p passage := by
  cases passage with
  | strip m forward =>
      change barCrossingValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p (stripBar m) (paths.strip m forward) =
        FreeGroup.lift readBar (PolygonPassage.strip m forward).word
      rw [barCrossingValue_read _ _ _ _ _ _ _ _ _ h₁₂ h₄₅ h₀₃, ← strip_word]
      by_cases hi : (stripSides m forward).1 = 0 <;> by_cases hk : (stripSides m forward).2 = 0 <;>
        simp [crossingWord, hi, hk]
  | midpoint i =>
      change mapLoops j oBase (pathClass (paths.midpoint i)) = FreeGroup.lift readBar 1
      rw [mapLoops_eq_pathGroupMap, map_core_eq_one _ _ _ _ _ _ _ _ h₁₂ h₄₅ h₀₃]
      simp

include h₁₂ h₄₅ h₀₃ in
/-- The products of the specified native passages along the four circuits
form a free basis of the four-bar fundamental group. -/
theorem PolygonPaths.freeBasis :
    ∃ B : FreeGroupBasis (Fin 4) (Loops Y (j oBase)),
      ∀ i, B i = ((polygonPassages i).map paths.passageLoop).prod := by
  obtain ⟨B, hB⟩ :=
    polygonWordValue_freeBasis H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p h₁₂ h₄₅ h₀₃
  refine ⟨B, fun i ↦ (hB i).trans ?_⟩
  apply congrArg List.prod
  exact List.map_congr_left (fun passage _ ↦ (paths.passageLoop_eq_word h₁₂ h₄₅ h₀₃ passage).symm)

include h₁₂ h₄₅ h₀₃ in
/-- The same four circuit products normally generate the actual group. -/
theorem PolygonPaths.normalClosure_eq_top :
    Subgroup.normalClosure (range fun i ↦ ((polygonPassages i).map paths.passageLoop).prod) = ⊤ := by
  have he : (fun i ↦ ((polygonPassages i).map paths.passageLoop).prod) =
      polygonWordValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p := by
    funext i
    apply congrArg List.prod
    exact List.map_congr_left (fun passage _ ↦ paths.passageLoop_eq_word h₁₂ h₄₅ h₀₃ passage)
  rw [he]
  exact normalClosure_polygonWordValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p h₁₂ h₄₅ h₀₃

end ExoticS4.KnotBar.FourBarAttachment

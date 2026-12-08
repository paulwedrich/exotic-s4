module

public import ExoticS4.Lib.Homological.EndTelescopeFractionsMulti
import all ExoticS4.Lib.Homological.DirectedComplex

/-!
# Comparing telescopes stage by stage

The telescopes of F l.3155–3166 appear with several stage gradings: the
bidegree-zero telescope `endTelescope f` has stages `A`, the shifted telescope
`shiftTelescope f` has stages `A.evenShift (n c) (n b)`, and the geometric
first-jet telescopes of X l.6042–6063 use `Handles.jetStage`. These gradings
agree propositionally but not definitionally. This file transports results
between them.

* **Stage maps.** A family of chain maps between the stages of two directed
  complexes, commuting with the transitions, induces a chain map of colimits
  (`DirectedComplex.StageMap.colimitMap`), compatible with the insertions,
  identities and composition. If the family has a stagewise inverse, the
  colimit map is bijective and a quasi-isomorphism
  (`StageMap.colimitMap_bijective`, `StageMap.colimitMap_quasiIso`).
* **Regrading.** `evenShiftCongr` and `toEvenShift` / `ofEvenShift` are the
  identity of the underlying module between gradings that agree.
* **Shift zero.** The bidegree-zero telescope `endTelescope f` and the shifted
  telescope of `f.toEvenShiftZero` (stages `A.evenShift (n 0) (n 0)`) are
  isomorphic by a chain map that matches the insertions and intertwines the
  inverted end actions (`endShiftCompare`, `endShiftCompare_incl`,
  `endShiftCompare_telescopeEnd`, `endShiftCompare_bijective`).
* **Fraction modules.** A linear equivalence intertwining two endomorphisms is a
  `k[X]`-linear equivalence of the polynomial modules (`aevalEquiv`). Hence the
  fraction map of `endTelescope f` is the fraction map of the shifted telescope
  followed by this equivalence (`endShiftFractionEquiv`,
  `endShiftFractionEquiv_shiftFractionMap`).

The geometric jet stages are compared in `Handles.JetTelescopeShift`.
-/

public section

namespace ExoticS4.GComplex

open Module Module.DirectLimit Polynomial

variable {k : Type} [CommRing k]

/-! ### Stage maps of directed complexes -/

namespace DirectedComplex

variable {ι : Type} [Preorder ι] [DecidableEq ι]

/-- A family of chain maps between the stages of two directed complexes,
commuting with the transitions. -/
structure StageMap (P Q : DirectedComplex k ι) where
  /-- The chain map at stage `i`. -/
  app : ∀ i, Hom (P.stage i) (Q.stage i)
  natural : ∀ i j (h : i ≤ j) (x : (P.stage i).V),
    (app j).f ((P.transition i j h).f x) = (Q.transition i j h).f ((app i).f x)

namespace StageMap

variable {P Q R : DirectedComplex k ι}

/-- The identity stage map. -/
@[expose] def id (P : DirectedComplex k ι) : StageMap P P :=
  ⟨fun i => Hom.id (P.stage i), fun _ _ _ _ => rfl⟩

/-- Composition of stage maps. -/
@[expose] def comp (ψ : StageMap Q R) (φ : StageMap P Q) : StageMap P R :=
  ⟨fun i => (ψ.app i).comp (φ.app i), fun i j h x => by
    change (ψ.app j).f ((φ.app j).f _) = (R.transition i j h).f ((ψ.app i).f ((φ.app i).f x))
    rw [φ.natural, ψ.natural]⟩

variable [Nonempty ι] [IsDirectedOrder ι]

/-- Every point of the colimit is inserted from a finite stage. -/
theorem _root_.ExoticS4.GComplex.DirectedComplex.exists_intoColimit_f (z : P.colimit.V) :
    ∃ (i : ι) (x : (P.stage i).V), (P.intoColimit i).f x = z := by
  obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of
    (show Module.DirectLimit (fun i => (P.stage i).V)
      (fun i j h => (P.transition i j h).f) from z)
  exact ⟨i, x, rfl⟩

private noncomputable def colimitMapLin (φ : StageMap P Q) : P.colimit.V →ₗ[k] Q.colimit.V :=
  lift k ι (fun i => (P.stage i).V) (fun i j h => (P.transition i j h).f)
    (fun i => (Q.intoColimit i).f ∘ₗ (φ.app i).f) fun i j h x => by
      change (Q.intoColimit j).f ((φ.app j).f ((P.transition i j h).f x)) =
        (Q.intoColimit i).f ((φ.app i).f x)
      rw [φ.natural, Q.intoColimit_transition]

private theorem colimitMapLin_incl (φ : StageMap P Q) (i : ι) (x : (P.stage i).V) :
    colimitMapLin φ ((P.intoColimit i).f x) = (Q.intoColimit i).f ((φ.app i).f x) :=
  lift_of (G := fun i => (P.stage i).V) (f := fun i j h => (P.transition i j h).f) _ _ x

/-- A stage map induces a chain map of the colimits, applying it at every
stage. -/
noncomputable def colimitMap (φ : StageMap P Q) : Hom P.colimit Q.colimit where
  f := colimitMapLin φ
  comm := LinearMap.ext fun z => by
    obtain ⟨i, x, rfl⟩ := exists_intoColimit_f z
    simp only [LinearMap.comp_apply]
    rw [← Hom.comm_apply, colimitMapLin_incl, colimitMapLin_incl, ← Hom.comm_apply,
      (φ.app i).comm_apply]
  deg_le h q := P.degree_le (h, q) _ fun i x hx => by
    change colimitMapLin φ ((P.intoColimit i).f x) ∈ Q.colimit.deg h q
    rw [colimitMapLin_incl]
    exact (Q.intoColimit i).deg_le h q ((φ.app i).deg_le h q hx)

theorem colimitMap_incl (φ : StageMap P Q) (i : ι) (x : (P.stage i).V) :
    (colimitMap φ).f ((P.intoColimit i).f x) = (Q.intoColimit i).f ((φ.app i).f x) :=
  colimitMapLin_incl φ i x

theorem colimitMap_mapH_incl (φ : StageMap P Q) (i : ι) (ξ : (P.stage i).H) :
    (colimitMap φ).mapH ((P.intoColimit i).mapH ξ) = (Q.intoColimit i).mapH ((φ.app i).mapH ξ) := by
  rw [← Hom.mapH_comp, ← Hom.mapH_comp]
  exact Hom.mapH_congr (colimitMap_incl φ i) ξ

theorem colimitMap_id (z : P.colimit.V) : (colimitMap (StageMap.id P)).f z = z := by
  obtain ⟨i, x, rfl⟩ := exists_intoColimit_f z
  exact colimitMap_incl _ i x

theorem colimitMap_comp (ψ : StageMap Q R) (φ : StageMap P Q) (z : P.colimit.V) :
    (colimitMap (ψ.comp φ)).f z = (colimitMap ψ).f ((colimitMap φ).f z) := by
  obtain ⟨i, x, rfl⟩ := exists_intoColimit_f z
  rw [colimitMap_incl, colimitMap_incl, colimitMap_incl]
  rfl

/-- Stage maps that are stagewise inverse induce inverse maps of colimits. -/
theorem colimitMap_leftInverse (φ : StageMap P Q) (ψ : StageMap Q P)
    (h : ∀ i x, (ψ.app i).f ((φ.app i).f x) = x) (z : P.colimit.V) :
    (colimitMap ψ).f ((colimitMap φ).f z) = z := by
  obtain ⟨i, x, rfl⟩ := exists_intoColimit_f z
  rw [colimitMap_incl, colimitMap_incl, h]

/-- A stage map with a stagewise inverse induces a bijective chain map of
colimits. -/
theorem colimitMap_bijective (φ : StageMap P Q) (ψ : StageMap Q P)
    (h₁ : ∀ i x, (ψ.app i).f ((φ.app i).f x) = x)
    (h₂ : ∀ i y, (φ.app i).f ((ψ.app i).f y) = y) :
    Function.Bijective (colimitMap φ).f :=
  ⟨Function.LeftInverse.injective (colimitMap_leftInverse φ ψ h₁),
    Function.RightInverse.surjective (colimitMap_leftInverse ψ φ h₂)⟩

theorem colimitMap_mapH_leftInverse (φ : StageMap P Q) (ψ : StageMap Q P)
    (h : ∀ i x, (ψ.app i).f ((φ.app i).f x) = x) (η : P.colimit.H) :
    (colimitMap ψ).mapH ((colimitMap φ).mapH η) = η := by
  rw [← Hom.mapH_comp]
  exact (Hom.mapH_congr (ψ := Hom.id _) (colimitMap_leftInverse φ ψ h) η).trans
    (Hom.mapH_id _ η)

/-- A stage map with a stagewise inverse induces a quasi-isomorphism of
colimits. -/
theorem colimitMap_quasiIso (φ : StageMap P Q) (ψ : StageMap Q P)
    (h₁ : ∀ i x, (ψ.app i).f ((φ.app i).f x) = x)
    (h₂ : ∀ i y, (φ.app i).f ((ψ.app i).f y) = y) :
    (colimitMap φ).QuasiIso :=
  ⟨Function.LeftInverse.injective (colimitMap_mapH_leftInverse φ ψ h₁),
    Function.RightInverse.surjective (colimitMap_mapH_leftInverse ψ φ h₂)⟩

end StageMap

end DirectedComplex

/-! ### Regrading the even shifts -/

/-- The identity of `A`, between even shifts whose shift parameters agree. -/
@[expose] def evenShiftCongr (A : GComplex k) {c b c' b' : ℤ} (hc : c = c') (hb : b = b') :
    Hom (A.evenShift c b) (A.evenShift c' b') where
  f := LinearMap.id
  comm := rfl
  deg_le h q _ hx := mem_deg_congr (A := A) hx (by rw [hc]) (by rw [hb])

/-- The identity of `A`, into an even shift by zero. -/
@[expose] def toEvenShift (A : GComplex k) {c b : ℤ} (hc : c = 0) (hb : b = 0) :
    Hom A (A.evenShift c b) where
  f := LinearMap.id
  comm := rfl
  deg_le h q _ hx := mem_deg_congr (A := A) hx (by rw [hc]; ring) (by rw [hb]; ring)

/-- The identity of `A`, out of an even shift by zero. -/
@[expose] def ofEvenShift (A : GComplex k) {c b : ℤ} (hc : c = 0) (hb : b = 0) :
    Hom (A.evenShift c b) A where
  f := LinearMap.id
  comm := rfl
  deg_le h q _ hx := mem_deg_congr (A := A) hx (by rw [hc]; ring) (by rw [hb]; ring)

/-- A chain map shifted by the same even bidegree on both sides. -/
@[expose] def Hom.evenShiftMap {A B : GComplex k} (φ : Hom A B) (c b : ℤ) :
    Hom (A.evenShift c b) (B.evenShift c b) where
  f := φ.f
  comm := φ.comm
  deg_le _ _ _ hx := φ.deg_le _ _ hx

/-! ### The bidegree-zero telescope as a shifted telescope -/

variable {A : GComplex k} (f : Hom A A)

/-- The stagewise identity from `endTelescope f` to the shifted telescope of
`f` with zero shift. -/
@[expose] def endShiftStageMap :
    DirectedComplex.StageMap (endTelescope f) (shiftTelescope f.toEvenShiftZero) where
  app n := A.toEvenShift (mul_zero _) (mul_zero _)
  natural i j h x := by
    change (f.iter (j - i)).f x = (f.f ^ (j - i)) x
    exact Hom.iter_apply f (j - i) x

/-- The stagewise identity from the shifted telescope of `f` with zero shift
to `endTelescope f`. -/
@[expose] def shiftEndStageMap :
    DirectedComplex.StageMap (shiftTelescope f.toEvenShiftZero) (endTelescope f) where
  app n := A.ofEvenShift (mul_zero _) (mul_zero _)
  natural i j h x := by
    change (f.f ^ (j - i)) x = (f.iter (j - i)).f x
    exact (Hom.iter_apply f (j - i) x).symm

/-- The comparison of the bidegree-zero telescope of `f` with the shifted
telescope of `f` at shift zero (F l.3155–3166). -/
noncomputable def endShiftCompare :
    Hom (endTelescope f).colimit (shiftTelescope f.toEvenShiftZero).colimit :=
  (endShiftStageMap f).colimitMap

/-- The inverse comparison. -/
noncomputable def shiftEndCompare :
    Hom (shiftTelescope f.toEvenShiftZero).colimit (endTelescope f).colimit :=
  (shiftEndStageMap f).colimitMap

/-- The comparison matches the insertions of numerators. -/
theorem endShiftCompare_incl (i : ℕ) (x : A.V) :
    (endShiftCompare f).f ((telescopeIncl f i).f x) = (shiftIncl f.toEvenShiftZero i).f x :=
  (endShiftStageMap f).colimitMap_incl i x

theorem shiftEndCompare_incl (i : ℕ) (x : A.V) :
    (shiftEndCompare f).f ((shiftIncl f.toEvenShiftZero i).f x) = (telescopeIncl f i).f x :=
  (shiftEndStageMap f).colimitMap_incl i x

theorem shiftEndCompare_endShiftCompare (z : (endTelescope f).colimit.V) :
    (shiftEndCompare f).f ((endShiftCompare f).f z) = z :=
  DirectedComplex.StageMap.colimitMap_leftInverse (endShiftStageMap f) (shiftEndStageMap f)
    (fun _ _ => rfl) z

theorem endShiftCompare_shiftEndCompare (z : (shiftTelescope f.toEvenShiftZero).colimit.V) :
    (endShiftCompare f).f ((shiftEndCompare f).f z) = z :=
  DirectedComplex.StageMap.colimitMap_leftInverse (shiftEndStageMap f) (endShiftStageMap f)
    (fun _ _ => rfl) z

/-- The two telescopes are isomorphic chain complexes. -/
theorem endShiftCompare_bijective : Function.Bijective (endShiftCompare f).f :=
  DirectedComplex.StageMap.colimitMap_bijective (endShiftStageMap f) (shiftEndStageMap f)
    (fun _ _ => rfl) fun _ _ => rfl

theorem endShiftCompare_quasiIso : (endShiftCompare f).QuasiIso :=
  DirectedComplex.StageMap.colimitMap_quasiIso (endShiftStageMap f) (shiftEndStageMap f)
    (fun _ _ => rfl) fun _ _ => rfl

/-- The comparison intertwines the inverted end actions. -/
theorem endShiftCompare_telescopeEnd (z : (endTelescope f).colimit.V) :
    (endShiftCompare f).f ((telescopeEnd f).f z) =
      (shiftTelescopeEnd f.toEvenShiftZero).f ((endShiftCompare f).f z) := by
  obtain ⟨i, x, rfl⟩ := (endTelescope f).exists_intoColimit_f z
  exact (congrArg (endShiftCompare f).f (telescopeEnd_incl f i x)).trans
    ((endShiftCompare_incl f i (f.f x)).trans
      ((shiftTelescopeEnd_incl f.toEvenShiftZero i x).symm.trans
        (congrArg (shiftTelescopeEnd f.toEvenShiftZero).f (endShiftCompare_incl f i x).symm)))

theorem endShiftCompare_mapH_incl (i : ℕ) (ξ : A.H) :
    (endShiftCompare f).mapH ((telescopeIncl f i).mapH ξ) =
      (shiftIncl f.toEvenShiftZero i).mapH ξ := by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  exact (shiftTelescope f.toEvenShiftZero).colimit.cls_congr _ _ (endShiftCompare_incl f i x)

theorem shiftEndCompare_mapH_incl (i : ℕ) (ξ : A.H) :
    (shiftEndCompare f).mapH ((shiftIncl f.toEvenShiftZero i).mapH ξ) =
      (telescopeIncl f i).mapH ξ := by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  exact (endTelescope f).colimit.cls_congr _ _ (shiftEndCompare_incl f i x)

/-- On cohomology the end action of `f` and its zero-shift version agree. -/
theorem shiftMapH_toEvenShiftZero (ξ : A.H) : shiftMapH f.toEvenShiftZero ξ = f.mapH ξ := by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rfl

theorem endShiftCompare_mapH_telescopeEnd (η : (endTelescope f).colimit.H) :
    (endShiftCompare f).mapH ((telescopeEnd f).mapH η) =
      shiftTelescopeEndH f.toEvenShiftZero ((endShiftCompare f).mapH η) := by
  obtain ⟨i, ξ, rfl⟩ := exists_telescopeIncl_mapH f η
  rw [telescopeEnd_mapH_incl, endShiftCompare_mapH_incl, endShiftCompare_mapH_incl,
    shiftTelescopeEndH_incl, shiftMapH_toEvenShiftZero]

/-! ### Fraction modules -/

section AEval

variable {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- A linear equivalence intertwining two endomorphisms, as a `k[X]`-linear
equivalence of the polynomial modules. -/
@[expose] noncomputable def aevalEquiv (φ : Module.End k M) (ψ : Module.End k N) (e : M ≃ₗ[k] N)
    (h : ∀ x, e (φ x) = ψ (e x)) : AEval' φ ≃ₗ[k[X]] AEval' ψ :=
  LinearEquiv.ofAEval φ (e.trans (AEval'.of ψ)) fun x => by
    change AEval'.of ψ (e (φ x)) = (X : k[X]) • AEval'.of ψ (e x)
    rw [AEval'.X_smul_of, h]

theorem aevalEquiv_of (φ : Module.End k M) (ψ : Module.End k N) (e : M ≃ₗ[k] N)
    (h : ∀ x, e (φ x) = ψ (e x)) (x : M) :
    aevalEquiv φ ψ e h (AEval'.of φ x) = AEval'.of ψ (e x) :=
  rfl

end AEval

theorem shiftEndCompare_mapH_shiftTelescopeEnd
    (η : (shiftTelescope f.toEvenShiftZero).colimit.H) :
    (shiftEndCompare f).mapH (shiftTelescopeEndH f.toEvenShiftZero η) =
      (telescopeEnd f).mapH ((shiftEndCompare f).mapH η) := by
  obtain ⟨i, ξ, rfl⟩ := exists_shiftIncl_mapH f.toEvenShiftZero η
  rw [shiftTelescopeEndH_incl, shiftEndCompare_mapH_incl, shiftEndCompare_mapH_incl,
    telescopeEnd_mapH_incl, shiftMapH_toEvenShiftZero]

theorem shiftEndCompare_mapH_endShiftCompare (η : (endTelescope f).colimit.H) :
    (shiftEndCompare f).mapH ((endShiftCompare f).mapH η) = η :=
  DirectedComplex.StageMap.colimitMap_mapH_leftInverse (endShiftStageMap f)
    (shiftEndStageMap f) (fun _ _ => rfl) η

theorem endShiftCompare_mapH_shiftEndCompare
    (η : (shiftTelescope f.toEvenShiftZero).colimit.H) :
    (endShiftCompare f).mapH ((shiftEndCompare f).mapH η) = η :=
  DirectedComplex.StageMap.colimitMap_mapH_leftInverse (shiftEndStageMap f)
    (endShiftStageMap f) (fun _ _ => rfl) η

/-- The comparison on cohomology, as a linear equivalence. -/
@[expose] noncomputable def endShiftCompareH :
    (endTelescope f).colimit.H ≃ₗ[k] (shiftTelescope f.toEvenShiftZero).colimit.H :=
  { (endShiftCompare f).mapH with
    invFun := (shiftEndCompare f).mapH
    left_inv := shiftEndCompare_mapH_endShiftCompare f
    right_inv := endShiftCompare_mapH_shiftEndCompare f }

/-- The comparison on cohomology as a `k[X]`-linear equivalence of the
fraction modules, with `X` acting by the inverted end actions. -/
@[expose] noncomputable def endShiftFractionEquiv :
    AEval' (shiftTelescopeEndH f.toEvenShiftZero) ≃ₗ[k[X]] AEval' (telescopeEnd f).mapH :=
  aevalEquiv _ _ (endShiftCompareH f).symm (shiftEndCompare_mapH_shiftTelescopeEnd f)

/-- The fraction map of `endTelescope f` is that of the zero-shift telescope,
followed by the comparison (F l.3155–3179). -/
theorem endShiftFractionEquiv_shiftFractionMap (ξ : A.H) :
    endShiftFractionEquiv f (shiftFractionMap f.toEvenShiftZero (AEval'.of _ ξ)) =
      telescopeFractionMap f (AEval'.of f.mapH ξ) := by
  rw [shiftFractionMap_of, telescopeFractionMap_of]
  refine (aevalEquiv_of _ _ _ (shiftEndCompare_mapH_shiftTelescopeEnd f) _).trans ?_
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  exact (endShiftCompare_mapH_incl f 0 ξ).symm

end ExoticS4.GComplex

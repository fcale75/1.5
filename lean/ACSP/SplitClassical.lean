import ACSP.UniformLattice
import ACSP.ClassLevels
import ACSP.ClassicalInput
import ACSP.SplitDepth

/-!
# Classical inputs for the test at a second split place

The Hecke basis at a fixed level does not depend on the character to
be excluded. When a determinant twist is tame, ask for a depth-zero vector
in each local component after a twist through the determinant.
-/
namespace ACSP.ClassSet
open Module Hecke OddDivision DoubleCoset Sp.Line Matrix
noncomputable section
variable {k A G T P : Type} [Field k] [Group A] [Group G] [Group T] [Field P]
    [TopologicalSpace A] {e : T →* A} {i : G →* T} {Γ U : Subgroup A} {ε : A → Bool}
    {j : SL P →* T} {O : Subring P} {t : ℕ}

structure SplitClassical (k : Type) [Field k] (e : T →* A) (i : G →* T)
    (j : SL P →* T) (O : Subring P) (t : ℕ) (Γ U : Subgroup A) (ε : A → Bool) where
  finite : Finite (Classes Γ U)
  Q : Type
  S : Q → Finset A
  a : Q → A
  mem : ∀ q, ∀ d ∈ S q, d ∈ doubleCoset (a q) U U
  unique : ∀ q, ∀ x ∈ doubleCoset (a q) U U, ∃! y, y ∈ S q ∧ y⁻¹*x ∈ U
  away : ∀ q g, ∀ d ∈ S q, d*e (j g) = e (j g)*d
  awayP : ∀ q g, ∀ d ∈ S q, d*e (i g) = e (i g)*d
  K : Type
  [field : NormedField K]
  [ultra : IsUltrametricDist K]
  [zero : CharZero K]
  σ : order K →+* k
  surj : Function.Surjective σ
  I : Type
  W : GaloisFamily K I Q
  sign : ∀ q, ∀ d ∈ S q, ε d = W.sign q
  B : Basis I K (Classes Γ U → K)
  eigen : EigenModNorm e W S (Γ := Γ) (U := U) B
  inc : GL (Fin 2) P →* A
  restrict : ∀ h, inc (SpecialLinearGroup.toGL h) = (e.comp j) h
  depth : ∀ l n, W.wild ≤ (W.determinantTwist l n).ker →
    B l ∘ mk Γ U ∈ twistedDepth inc GeneralLinearGroup.det (principalGL O t) K

attribute [instance] SplitClassical.field SplitClassical.ultra SplitClassical.zero

variable [TopologicalSpace P] [IsTopologicalGroup A] [CharP k 2]
    {ψ : P → kˣ} {a b q s : P} {v : k} {u : SL P}

omit [TopologicalSpace P] in
theorem SplitClassical.restriction (C : SplitClassical k e i j O t Γ U ε)
    {l : C.I} (sc : C.W.Scalar l) : C.B l ∘ DoubleCoset.mk Γ U ∈ depthZero O t (e.comp j) C.K := by
  obtain ⟨n,hn⟩ := C.W.trivial_twist C.σ sc
  exact split_depth O t C.restrict (C.depth l n hn)

def SplitClassical.input (C : SplitClassical k e i j O t Γ U ε)
    (cj : Continuous (e.comp j)) (D : Sp.Line.Level O ψ a b q s)
    (test : meets O ψ a b q s t v) (nv : v ≠ 0)
    (hu : Value ψ (integralRing O) q s (Sp.Line.dual a b) u v) :
    SplitInput k e i (j ∘ D.kernel.subtype) (j u) Γ U ε where
  finite := C.finite
  Q := C.Q
  S := C.S
  reps l := Representatives.of_double_coset (C.a l) (C.mem l) (C.unique l)
  away l := C.away l u
  awayP := C.awayP
  K := C.K
  σ := C.σ
  surj := C.surj
  I := C.I
  P := C.W
  sign := C.sign
  B := C.B
  eigen := C.eigen
  depth l h z := by
    have eq : (fun x : D.kernel => e (z * (j ∘ D.kernel.subtype) x)) =
        (fun x => e z * (e.comp j) x.val) := funext fun _ => map_mul e _ _
    rw [eq]
    exact D.comparison test nv hu cj (e z) (C.restriction h)

open Sp
variable {F N : Type} [Field F] [CommGroup N] [TopologicalSpace T] [IsTopologicalGroup T]
    {ν : A →* N} {Δ : Subgroup T} {C : NormKernel ν Γ Δ e} {p : SL F →* T}
    {R : Subring F} {c d : Fˣ}

theorem SplitLevels.cosets [IsLocalRing R] (L : SplitLevels R C p c d ε)
    (ap : Approximation e p Δ Γ)
    (arith : ∀ U ∈ L.good, Nonempty (SplitClassical k e p j O t Γ U.toSubgroup ε))
    (cj : Continuous j) (D : Sp.Line.Level O ψ a b q s)
    (test : meets O ψ a b q s t v) (nv : v ≠ 0)
    (hu : Value ψ (integralRing O) q s (Sp.Line.dual a b) u v) :
    CosetLevels k e p (j ∘ D.kernel.subtype) (j u) Γ Δ (Line.integral R c) ε (signs d) := by
  intro f lc rat fix
  obtain ⟨V,hV,co⟩ := L.coarse (periods f) (C.classes.open_periods lc rat) fix
  obtain ⟨U,hU,lev⟩ := L.fine _ V hV co
  obtain ⟨x,ex⟩ := extend lev f rat (fun _ h => h)
  exact ⟨U.toSubgroup,x,ex,U.isOpen,(L.full U hU).conjugations ap,
    ⟨(arith U hU).some.input (C.emb.continuous.comp cj) D test nv hu⟩⟩

end
end ACSP.ClassSet

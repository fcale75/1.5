import ACSP.CechGluing
import ACSP.InversionLocalFrame

/-! # The action of inversion on the Čech complex -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules)
    (D : Atlas X s o)

variable [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))]

def originIndex : indices D 0 := ⟨{o},Finset.singleton_subset_iff.mpr D.origin,Finset.card_singleton _⟩

local instance faceModule {n : ℕ} (J : D.faces n) :
    Module Γ(X,D.intersection J) (term p M D J.val) :=
  inferInstanceAs (Module Γ(X,D.intersection J) Γ(M,D.intersection J))

/-- Inversion on sections on invariant opens, and evaluation on the
one open containing the origin. -/
structure Symmetry (inv : s ≫ s = 𝟙 X) where
  act : ∀ J, term p M D J →ₗ[k] term p M D J
  twice : ∀ J, Function.Involutive (act J)
  natural : ∀ {J K : Finset X} (h : J ⊆ K) x, act K (res p M D h x) = res p M D h (act J x)
  semi : ∀ {n : ℕ} (J : D.faces n) (a : Γ(X,D.intersection J)) x,
    act J.val (a • x) = (onFace D inv J).hom a • act J.val x
  ev : term p M D {o} →ₗ[k] k
  fixed : ∀ x, ev (act {o} x) = ev x

variable {p M D} {inv : s ≫ s = 𝟙 X} (R : Symmetry p M D inv)

def action (n : ℕ) : group p M D n →ₗ[k] group p M D n where
  toFun x J := R.act J.val (x J)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a c := funext fun J => map_smul (R.act J.val) a (c J)

theorem read_action (n : ℕ) (J : Finset X) (c : group p M D n) :
    readAt p M D n J (action R n c) = R.act J (readAt p M D n J c) := by
  unfold readAt
  split
  · rfl
  · exact (map_zero _).symm

theorem commute (n : ℕ) (c : group p M D n) :
    d p M D n (action R n c) = action R (n+1) (d p M D n c) := by
  funext J
  change d p M D n (action R n c) J = R.act J.val (d p M D n c J)
  simp only [d_apply,map_sum,R.natural,read_action]

def evaluation : group p M D 0 →ₗ[k] k where
  toFun c := R.ev (c (originIndex D))
  map_add' _ _ := map_add _ _ _
  map_smul' a c := map_smul R.ev a (c (originIndex D))

variable (p M D) in
def indexOne : Prop :=
  Subsingleton Γ(M,⊤) ∧ ∀ n, ∀ c : group p M D (n+2), d p M D (n+2) c = 0 →
    ∃ b, d p M D (n+1) b = c

variable [CharP k 2]

def complex (van : indexOne p M D) : Cochains k D inv where
  C := group p M D
  d := d p M D
  s := action R
  twice _ c := funext fun J => R.twice J.val (c J)
  sq := square p M D
  comm := commute R
  vanish := van.2
  act n := inferInstanceAs (Module (D.functions n)
    ((J : D.faces n) → Γ(M,D.intersection J)))
  semi _ a x := funext fun J => R.semi J (a J) (x J)
  ev := evaluation R
  invariant c := R.fixed (c (originIndex D))
  noSections := injective p M D van.1

end
end ACSP.Inversion.ProjectivePair.Cech

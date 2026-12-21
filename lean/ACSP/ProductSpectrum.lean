import ACSP.EvenValuation
import ACSP.FullLevelProduct

/-!
# Lemma 4.14 for sums of products

At a good place there is one pair of models for the two entire
spaces. Every summand therefore factors through the same functions
of two variables. The compact support argument applies to their sum.
-/
namespace ACSP.Balls
open Sp.Line ClassSet Matrix IsLocalRing Module
noncomputable section
variable {P G T k : Type} [Field P] [Group G] [Group T] [Field k]
    {W Z : Submodule k (T → k)}

def away (i : G →* T) (W : Submodule k (T → k)) : Submodule k (W →ₗ[k] T → k) :=
  Submodule.span k {A | ∃ s : T, (∀ g, Commute (i g) s) ∧ ∀ y : W, A y = right k s y.val}

theorem coeff_away {X : Type} {R : G → X → k} {i : G →* T}
    (all : ∀ y ∈ W, Coeff i R y) {A : W →ₗ[k] T → k} (h : A ∈ away i W)
    (y : W) : Coeff i R (A y) := by
  change A y ∈ coefficientsSpace i R
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨s,hs,eq⟩ := h
    rw [eq]
    exact (all _ y.property).translate _ hs
  | zero => exact (coefficientsSpace i R).zero_mem
  | add _ _ _ _ ha hb => exact (coefficientsSpace i R).add_mem ha hb
  | smul a _ _ ha => exact (coefficientsSpace i R).smul_mem a ha

theorem coeff_product [FiniteDimensional k W] {i : G →* T} {X Y : Type} {R : G → X → k}
    {S : G → Y → k} (hw : ∀ y ∈ W, Coeff i R y) (hz : ∀ y ∈ Z, Coeff i S y)
    (D : Dual k W ≃ₗ[k] Z) {A : W →ₗ[k] T → k} {B : Z →ₗ[k] T → k}
    (ha : A ∈ away i W) (hb : B ∈ away i Z) :
    Coeff i (fun g (x : X × Y) => R g x.1 * S g x.2) (product D A B) := by
  let R' := fun g (x : X × Y) => R g x.1 * S g x.2
  change product D A B ∈ coefficientsSpace i R'
  rw [product_eq_sum D A B (finBasis k W)]
  exact Submodule.sum_mem _ (fun _ _ =>
    (coeff_away hw ha _).multiply (coeff_away hz hb _))

def EvenSpectrum (i : SL P →* T) (ψ : P → kˣ) (O : Subring P) (z : T → k) : Prop :=
  ∀ (L : (T → k) →ₗ[k] k) (l : P),
    (∀ r g, L (right k (i (n r*g)) z) = (ψ (r*l) : k) * L (right k (i g) z)) →
    ∀ g, L (right k (i g) z) ≠ 0 → EvenVal O l

variable [TopologicalSpace P] [IsTopologicalRing P] [CharZero P] [LocallyCompactSpace P]
    [T2Space P] [TotallyDisconnectedSpace P] {i : SL P →* T}
    {ψ : P → kˣ} {b : SL P →* Sp.GroupSp (Fin 3) P}
    {d : Sp.CharacterData ψ} [IsLocalRing d.O] {cl : IsClopen (d.O : Set P)}
    {axis : Sp.ActsOnPair 2 b} {U : Submodule k (T → k)} {p : SL P → SL P}

theorem UnitBall.product_even [FiniteDimensional k W] (H : UnitBall i b axis d cl U)
    (θ : T ≃* T) (comm : ∀ g, θ (i g) = i (p g))
    (M : (Matrix (Fin 2) (Fin 2) P)ˣ)
    (conj : ∀ g, (p g).val * M.val = M.val * g.val)
    (Q : ℕ) (α : k ≃+* k) (coeff : ∀ x, α x = x^Q)
    (integral : (Q:P)*M.val.det ∈ d.O)
    (inert : ¬IsSquare (-(residue d.O ⟨_,integral⟩)))
    (le : W ≤ U) (tw : ∀ z ∈ Z, ∃ w ∈ W, z = fun t => w (θ t)^Q)
    (D : Dual k W ≃ₗ[k] Z) {A : W →ₗ[k] T → k} {B : Z →ₗ[k] T → k}
    (ha : A ∈ away i W) (hb : B ∈ away i Z) :
    EvenSpectrum i ψ d.O (product D A B) := by
  obtain ⟨c,hc,nc,hci,R,S,ph,ps,r,s⟩ := H.phases θ comm M rfl conj Q α coeff
  have first : ∀ w ∈ W, Coeff i R w := fun w hw => r w (le hw)
  have second : ∀ z ∈ Z, Coeff i S z := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := tw z hz
    exact s _ (le hw)
  have unit : IsUnit (⟨c,hc⟩ : d.O) := isUnit_iff_exists.mpr
    ⟨⟨_,hci⟩,Subtype.ext (mul_inv_cancel₀ nc),Subtype.ext (inv_mul_cancel₀ nc)⟩
  intro L l eq g nz
  obtain ⟨x,y,rfl⟩ := binary_values d ph ps (coeff_product first second D ha hb) L eq nz
  exact binary_even d.valuation inert unit x y

end
end ACSP.Balls

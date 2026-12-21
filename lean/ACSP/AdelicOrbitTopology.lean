import ACSP.AdelicIntersectionLevel
import Mathlib.Topology.Homeomorph.Quotient

/-! # The topology and fibers of the adelic orbit map

Start with the product of the finite adelic group and the domain.
Its map to the space used for the Hecke calculation is an open
quotient with precisely the rational and level equivalences. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel Topology Filter
noncomputable section
variable {I Γ R D k : Type} [Group Γ] [Group R] [TopologicalSpace D] [MulAction Γ D]
    [Field k] {t : ℕ} [Fact t.Prime] {q : ℕ} {a : GroupAt ℚ_[t] I}
    (δ : Γ →* R) (τ : Γ →* GroupAt ℚ_[t] I) (U : Subgroup R)
local notation "G" => GroupAt ℚ_[t] I
local notation "P" q => LocalLevel.principal t I q
local notation "J" q:max a:max => LocalLevel.intersection q a
variable [TopologicalSpace R] [IsTopologicalGroup R] [ContinuousConstSMul Γ D]
local notation "Raw" => (R × GroupAt ℚ_[t] I) × D
variable (V : LocalLevel t I)

instance : ContinuousConstSMul Γ (Label δ τ U V) := ⟨fun _ => continuous_of_discreteTopology⟩

def labelMap (x : R × G) : Label δ τ U V := label δ τ U V x.1 x.2

theorem label_quotient (op : IsOpen (U : Set R)) :
    IsOpenQuotientMap (labelMap δ τ U V) := by
  have o : IsOpen (U.prod V.group : Set (R × G)) := op.prod V.property.1
  let _ : DiscreteTopology ((R × G) ⧸ U.prod V.group) := QuotientGroup.discreteTopology o
  refine ⟨?_,?_,fun _ _ => isOpen_discrete _⟩
  · intro z
    obtain ⟨r,g,rfl⟩ := label_rep z
    exact ⟨(r,g),rfl⟩
  exact (continuous_of_discreteTopology
    (f := fun w : (R × G) ⧸ U.prod V.group => (⟨w⟩ : Label δ τ U V))).comp
      QuotientGroup.continuous_mk

def orbit (z : Raw) : Space δ τ U D V := point z.1.1 z.1.2 z.2

theorem orbit_quotient (op : IsOpen (U : Set R)) :
    IsOpenQuotientMap (orbit (D := D) δ τ U V) := by
  have h := label_quotient δ τ U V op
  have m : IsOpenQuotientMap (Prod.map (labelMap δ τ U V) (id : D → D)) :=
    ⟨h.surjective.prodMap Function.surjective_id,h.continuous.prodMap continuous_id,
      h.isOpenMap.prodMap IsOpenMap.id⟩
  exact MulAction.isOpenQuotientMap_quotientMk.comp m

def related (z w : Raw) : Prop :=
  ∃ (γ : Γ) (u : R × G), u ∈ U.prod V.group ∧
    z.1 = (δ.prod τ) γ * w.1 * u ∧ z.2 = γ • w.2

omit [TopologicalSpace R] [IsTopologicalGroup R] [TopologicalSpace D] [ContinuousConstSMul Γ D] in
theorem orbit_eq (z w : Raw) :
    orbit δ τ U V z = orbit δ τ U V w ↔ related δ τ U V z w := by
  constructor
  · intro e
    obtain ⟨γ,h⟩ := MulAction.orbitRel_apply.mp (Quotient.exact e)
    have he : (QuotientGroup.mk ((δ.prod τ) γ * w.1) : (R × G) ⧸ U.prod V.group) =
        QuotientGroup.mk z.1 := congrArg (fun x : Label δ τ U V × D => x.1.val) h
    exact ⟨γ,_,QuotientGroup.eq.mp he,(mul_inv_cancel_left _ _).symm,(congrArg Prod.snd h).symm⟩
  rintro ⟨γ,u,hu,h,e⟩
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  refine ⟨γ,Prod.ext ?_ e.symm⟩
  change (⟨QuotientGroup.mk ((δ.prod τ) γ * w.1)⟩ : Label δ τ U V) =
    ⟨QuotientGroup.mk z.1⟩
  rw [h,QuotientGroup.mk_mul_of_mem _ hu]

structure OrbitSpace (δ : Γ →* R) (τ : Γ →* GroupAt ℚ_[t] I) (U : Subgroup R)
    (D : Type) [TopologicalSpace D] [MulAction Γ D] (V : LocalLevel t I) where
  points : Type
  [top : TopologicalSpace points]
  uniformize : C((R × GroupAt ℚ_[t] I) × D,points)
  quotient : IsQuotientMap uniformize
  fibers : ∀ z w, uniformize z = uniformize w ↔ related δ τ U V z w

attribute [local instance] OrbitSpace.top

variable {δ τ U V}
variable (T : OrbitSpace δ τ U D V) (op : IsOpen (U : Set R))

def OrbitSpace.chart (op : IsOpen (U : Set R)) : Space δ τ U D V ≃ₜ T.points :=
  let f : C((Raw),Space δ τ U D V) :=
    ⟨_,(orbit_quotient (D := D) δ τ U V op).continuous⟩
  let h : IsQuotientMap f := (orbit_quotient δ τ U V op).isQuotientMap
  let e := Homeomorph.Quotient.congrRight (r := Setoid.ker f) (r' := Setoid.ker T.uniformize)
    (fun x y => (orbit_eq δ τ U V x y).trans (T.fibers x y).symm)
  h.homeomorph.symm.trans (e.trans T.quotient.homeomorph)

theorem OrbitSpace.chart_point (r : R) (g : G) (d : D) :
    T.chart op (point r g d) = T.uniformize ((r,g),d) := by
  let f : C((Raw),Space δ τ U D V) := ⟨_,(orbit_quotient (D := D) δ τ U V op).continuous⟩
  have h : IsQuotientMap f := (orbit_quotient δ τ U V op).isQuotientMap
  have e : h.homeomorph.symm (point r g d) =
      Quotient.mk (Setoid.ker f) ((r,g),d) := h.homeomorph.symm_apply_apply (Quotient.mk (Setoid.ker f) ((r,g),d))
  unfold OrbitSpace.chart
  simp only [Homeomorph.trans_apply]
  rw [e]
  rfl

def OrbitSpace.standard (δ : Γ →* R) (τ : Γ →* GroupAt ℚ_[t] I) (U : OpenSubgroup R)
    (D : Type) [TopologicalSpace D] [MulAction Γ D] [ContinuousConstSMul Γ D]
    (V : LocalLevel t I) : OrbitSpace δ τ U.toSubgroup D V where
  points := Space δ τ U.toSubgroup D V
  uniformize := ⟨_,(orbit_quotient δ τ U.toSubgroup V U.isOpen).continuous⟩
  quotient := (orbit_quotient δ τ U.toSubgroup V U.isOpen).isQuotientMap
  fibers := orbit_eq δ τ U.toSubgroup V

end
end ACSP.Picard.Sim.Ball.DoubleCosets

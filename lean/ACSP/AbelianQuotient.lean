import ACSP.Characters
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Passing from the congruence kernel to its topological abelianization

Take the quotient by the closure of the abstract commutator. Construct
the induced action, descend the sign and apply the prime-field argument
of Proposition 3.1 on the quotient.
-/
namespace ACSP.Kernel
open Characters

variable {C Γ : Type*} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [Group Γ]

abbrev Ab (C : Type*) [Group C] [TopologicalSpace C] [IsTopologicalGroup C] :=
  Additive (TopologicalAbelianization C)

def q (C : Type*) [Group C] [TopologicalSpace C] [IsTopologicalGroup C] :
    C →* TopologicalAbelianization C :=
  QuotientGroup.mk' _

theorem onto : Function.Surjective (q C) := QuotientGroup.mk'_surjective _

theorem hausdorff : T2Space (Ab C) := by
  have : IsClosed ((commutator C).topologicalClosure : Set C) :=
    (commutator C).isClosed_topologicalClosure
  exact inferInstanceAs (T2Space (TopologicalAbelianization C))

theorem open_basis {C : Type*} [Group C] [TopologicalSpace C] [NonarchimedeanGroup C] : NonarchimedeanAddGroup (Ab C) := by
  refine { is_nonarchimedean := ?_ }
  intro U hU
  have near : q C ⁻¹' (Additive.ofMul ⁻¹' U) ∈ nhds (1 : C) := by
    have c : Continuous (q C) := QuotientGroup.continuous_mk
    apply c.continuousAt.preimage_mem_nhds
    rw [map_one]
    exact hU
  obtain ⟨V,hV⟩ := NonarchimedeanGroup.is_nonarchimedean _ near
  let H := V.toSubgroup.map (q C)
  have op : IsOpen (H : Set (TopologicalAbelianization C)) :=
    QuotientGroup.isOpenMap_coe _ V.isOpen
  refine ⟨⟨H.toAddSubgroup,op⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hV hx

/-- The universal property for continuous maps to Hausdorff abelian groups. -/
def descended {D : Type*} [CommGroup D] [TopologicalSpace D] [T2Space D]
    (f : C →* D) (hf : Continuous f) : TopologicalAbelianization C →* D :=
  QuotientGroup.lift _ f ((commutator C).topologicalClosure_minimal
    (Abelianization.commutator_subset_ker f) (isClosed_singleton.preimage hf))

theorem descended_q {D : Type*} [CommGroup D] [TopologicalSpace D] [T2Space D]
    (f : C →* D) (hf : Continuous f) (x : C) : descended f hf (q C x) = f x := rfl

theorem descended_continuous {D : Type*} [CommGroup D] [TopologicalSpace D] [T2Space D]
    (f : C →* D) (hf : Continuous f) : Continuous (descended f hf) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hf

variable [MulDistribMulAction Γ C] [ContinuousConstSMul Γ C]

def induced (g : Γ) : Ab C →+ Ab C := by
  have : T2Space (TopologicalAbelianization C) := hausdorff
  exact MonoidHom.toAdditive (descended ((q C).comp (MulDistribMulAction.toMonoidHom C g))
    (QuotientGroup.continuous_mk.comp (continuous_const_smul g)))

theorem induced_q (g : Γ) (x : C) : induced g (Additive.ofMul (q C x)) =
    Additive.ofMul (q C (g • x)) := rfl

@[instance_reducible] def action (Γ C : Type*) [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [Group Γ] [MulDistribMulAction Γ C] [ContinuousConstSMul Γ C] :
    DistribMulAction Γ (Ab C) where
  smul g a := induced (C := C) g a
  one_smul a := by
    obtain ⟨x,h⟩ := onto a.toMul
    have e : a = Additive.ofMul (q C x) := congrArg Additive.ofMul h.symm
    rw [e]
    change Additive.ofMul (q C ((1 : Γ) • x)) = _
    rw [one_smul]
  mul_smul g h a := by
    obtain ⟨x,hx⟩ := onto a.toMul
    have e : a = Additive.ofMul (q C x) := congrArg Additive.ofMul hx.symm
    rw [e]
    change induced (C := C) (g*h) (Additive.ofMul (q C x)) = induced (C := C) g (induced h (Additive.ofMul (q C x)))
    rw [induced_q,induced_q,induced_q,mul_smul]
  smul_zero g := (induced g).map_zero
  smul_add g := (induced g).map_add

attribute [local instance] action

theorem induced_continuous : ContinuousConstSMul Γ (Ab C) := by
  constructor
  intro g
  apply (QuotientGroup.isQuotientMap_mk (commutator C).topologicalClosure).continuous_iff.mpr
  have c : Continuous (q C) := QuotientGroup.continuous_mk
  have eq : (fun x : C => g • (Additive.ofMul (q C x))) =
      (fun x : C => Additive.ofMul (q C (g • x))) := funext (induced_q (C := C) g)
  change Continuous (fun x : C => g • (Additive.ofMul (q C x)))
  rw [eq]
  exact c.comp (show Continuous (fun x : C => g • x) from continuous_const_smul g)

theorem smul_q (g : Γ) (x : C) : g • Additive.ofMul (q C x) =
    Additive.ofMul (q C (g • x)) := induced_q g x

theorem q_surject (a : Ab C) : ∃ x : C, Additive.ofMul (q C x) = a := by
  obtain ⟨x,h⟩ := onto a.toMul
  exact ⟨x,congrArg Additive.ofMul h⟩

def InvariantCharacters (Γ C B : Type*) [Group Γ] [Group C] [TopologicalSpace C]
    [MulDistribMulAction Γ C] [AddCommGroup B] : Prop :=
  ∀ f : C → B, (∀ x y, f (x*y) = f x + f y) → IsLocallyConstant f →
    ∀ (g : Γ) (x : C), f (g • x) = f x

/-- The metaplectic assertion concerns only invariant characters on the
original kernel. Invariance is tested on the acting perfect group. -/
def Metaplectic (Γ : Type*) [Group Γ] [MulDistribMulAction Γ C]
    (κ : C →* Multiplicative (ZMod 2)) : Prop :=
  ∀ f : C → Tor, (∀ x y, f (x*y) = f x + f y) → IsLocallyConstant f →
    (∀ (g : Γ) (x : C), f (g • x) = f x) → ∀ x, κ x = 1 → f x = 0

theorem fixed_on_quotient (prime : ∀ p : ℕ, p.Prime → InvariantCharacters Γ C (ZMod p)) :
    ModPFixed (A := Ab C) Γ := by
  intro p hp f lc g a
  obtain ⟨x,rfl⟩ := q_surject a
  rw [smul_q]
  apply prime p hp (fun x => f (Additive.ofMul (q C x))) _ _ g x
  · intro y z
    rw [map_mul,ofMul_mul,map_add]
  · exact lc.comp_continuous (show Continuous (fun z => Additive.ofMul (q C z))
      from QuotientGroup.continuous_mk)

/-- A topological isomorphism from C modulo the closure of its commutator
to the group of order two. Its composite with the projection is the
specified sign on C. -/
theorem abelianization {C : Type*} [Group C] [TopologicalSpace C]
    [NonarchimedeanGroup C] [CompactSpace C] [Group.IsPerfect Γ]
    [MulDistribMulAction Γ C] [ContinuousConstSMul Γ C]
    (κ : C →* Multiplicative (ZMod 2)) (cont : Continuous κ)
    (surj : Function.Surjective κ) (met : Metaplectic Γ κ)
    (prime : ∀ p : ℕ, p.Prime → InvariantCharacters Γ C (ZMod p)) :
    ∃ E : Ab C ≃ₜ+ ZMod 2, ∀ x : C, E (Additive.ofMul (q C x)) = (κ x).toAdd := by
  have : ContinuousConstSMul Γ (Ab C) := induced_continuous
  have : T2Space (Ab C) := hausdorff
  have : NonarchimedeanAddGroup (Ab C) := open_basis
  let sign : Ab C →+ ZMod 2 := MonoidHom.toAdditiveLeft (descended κ cont)
  have hsign (x : C) : sign (Additive.ofMul (q C x)) = (κ x).toAdd := rfl
  have ontoSign : Function.Surjective sign := by
    intro y
    obtain ⟨x,hx⟩ := surj (Multiplicative.ofAdd y)
    exact ⟨_,(hsign x).trans (congrArg Multiplicative.toAdd hx)⟩
  have kill : ∀ f : Ab C →+ Tor, IsLocallyConstant f → Fixed Γ f →
      ∀ a, sign a = 0 → f a = 0 := by
    intro f lc inv a ha
    obtain ⟨x,rfl⟩ := q_surject a
    apply met (fun z => f (Additive.ofMul (q C z))) _ _ _ x
    · exact congrArg Multiplicative.ofAdd ha
    · intro y z
      rw [map_mul,ofMul_mul,map_add]
    · exact lc.comp_continuous (show Continuous (fun z => Additive.ofMul (q C z))
        from QuotientGroup.continuous_mk)
    · intro g z
      rw [← smul_q]
      exact inv g _
  have cs : Continuous sign := descended_continuous κ cont
  obtain ⟨E,hE⟩ := sign_iso Γ (fixed_on_quotient prime) sign cs ontoSign kill
  exact ⟨E,fun x => (hE _).trans (hsign x)⟩

end ACSP.Kernel

import ACSP.DoubleClass
import ACSP.MetaplecticCoordinates

/-! # The abelianization and the existence of a class of order two -/
namespace ACSP.Arithmetic
open Kernel Topology Hermitian Hermitian.QuaternionModel NumberField
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

/-- Here C is the kernel in the given rational coordinates, and ρ is the
finite diagonal in the basis used for calculating local cohomology. -/
structure AbelianDichotomy {R G : Type} [Group R] [Group G] [TopologicalSpace G]
    (ρ : R →* G) (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C] : Prop where
  finite : Finite (Ab C)
  bound : Nat.card (Ab C) ∣ 2
  order : Nat.card (Ab C) = 2 ↔ HasDoubleClass ρ
  iso : Nonempty (Ab C ≃ₜ+ ZMod 2) ↔ HasDoubleClass ρ

theorem AbelianDichotomy.card_eq {R G C : Type} [Group R] [Group G] [TopologicalSpace G]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C] {ρ : R →* G}
    (h : AbelianDichotomy ρ C) (size : Nat.card (MeasurableMeta ρ) ∣ 2) :
    Nat.card (Ab C) = Nat.card (MeasurableMeta ρ) := by
  rcases (Nat.dvd_prime Nat.prime_two).mp size with one|two
  · rcases (Nat.dvd_prime Nat.prime_two).mp h.bound with a|b
    · exact a.trans one.symm
    obtain ⟨z,nz,_⟩ := h.order.mp b
    exact (nz ((Nat.card_eq_one_iff_unique.mp one).1.elim z 0)).elim
  obtain ⟨z,nz,_⟩ := (Nat.card_eq_two_iff' 0).mp two
  exact (h.order.mpr ⟨z,nz,killed_by_two two z⟩).trans two.symm

variable {R G S : Type} [Group R] [Group G] [Group S] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    [Group.IsPerfect R] (ρ : R →* G) (U : OpenSubgroup G) (cp : IsCompact (U : Set G))
    (α : S ≃* R)

theorem abelian_dichotomy (dense : DenseRange ρ)
    (bound : (circleCharacters (GroupOf ρ U) (p ρ U).ker).ncard ∣ 2)
    (vanish : ∀ ℓ : ℕ, ℓ.Prime →
      ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ), invariantCharacters (ρ.comp α.toMonoidHom) U k) :
    AbelianDichotomy ρ (congruence (ρ.comp α.toMonoidHom) U cp).ker := by
  obtain ⟨e,he⟩ := change_completion ρ U cp α
  have all : ∀ ℓ : ℕ, ℓ.Prime →
      ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ), invariantCharacters ρ U k := by
    intro ℓ hl
    obtain ⟨k,f,c,v⟩ := vanish ℓ hl
    exact ⟨k,f,c,Detection.descend_invariants (p := p ρ U) (q := p (ρ.comp α.toMonoidHom) U)
      (f := e.toMonoidHom) (η := MonoidHom.id G) e.continuous e.surjective Function.injective_id he v⟩
  obtain ⟨card,fin,iso⟩ := abelian_of_invariant_bound ρ U cp all bound
  let t := abEquiv (change_kernel ρ U cp α).some
  have eq := (Nat.card_congr t.toEquiv).trans card
  have iff₂ := Iff.intro (double_class_of_two ρ U cp dense) (two_of_double_class ρ U cp dense bound)
  refine ⟨Finite.of_injective t t.injective,(dvd_of_eq eq).trans bound,?_,?_⟩
  · rw [eq]
    exact iff₂
  constructor
  · rintro ⟨a⟩
    apply iff₂.mp
    exact eq.symm.trans ((Nat.card_congr a.toEquiv).trans
      (Nat.card_eq_fintype_card.trans (ZMod.card 2)))
  exact fun z => ⟨t.trans (iso (iff₂.mpr z)).some⟩

end
end ACSP.Arithmetic

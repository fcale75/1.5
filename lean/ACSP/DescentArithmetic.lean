import ACSP.DescentTower
import ACSP.FiniteDescent
import ACSP.LatticeGenerators

/-! # One arithmetic level suffices for every degree-one descent group -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular
noncomputable section
variable {Γ A : Type} [Group Γ] [Group A] [TopologicalSpace A]

structure ArithmeticFiniteness (ι : Γ →* A) : Prop where
  classes : ∃ S : Set A, IsCompact S ∧ ∀ x : A, ∃ γ : Γ, ∃ s ∈ S, x = ι γ * s
  generators : ∃ H : OpenSubgroup A, IsCompact (H : Set A) ∧ Group.FG (H.toSubgroup.comap ι)

variable [IsTopologicalGroup A] {ι : Γ →* A}

theorem ArithmeticFiniteness.fg (h : ArithmeticFiniteness ι) (U : Subgroup A)
    (op : IsOpen (U : Set A)) (cp : IsCompact (U : Set A)) (x : A) :
    Group.FG (U.comap ((MulAut.conj x⁻¹).toMonoidHom.comp ι)) := by
  obtain ⟨H,hc,fg⟩ := h.generators
  rw [← Subgroup.comap_comap]
  let V := U.comap (MulAut.conj x⁻¹).toMonoidHom
  have vo : IsOpen (V : Set A) :=
    op.preimage (show Continuous (MulAut.conj x⁻¹).toMonoidHom from
      (continuous_const.mul continuous_id).mul continuous_const)
  have vc : IsCompact (V : Set A) := by
    have e : (V : Set A) = MulAut.conj x '' (U : Set A) := by
      ext y
      change MulAut.conj x⁻¹ y ∈ U ↔ _
      rw [map_inv]
      constructor
      · intro hy
        exact ⟨_,hy,(MulAut.conj x).apply_symm_apply y⟩
      rintro ⟨z,hz,rfl⟩
      change (MulAut.conj x).symm (MulAut.conj x z) ∈ U
      rw [MulEquiv.symm_apply_apply]
      exact hz
    rw [e]
    exact cp.image ((continuous_const.mul continuous_id).mul continuous_const)
  apply Cosets.fg_interchange (H.toSubgroup.comap ι)
  · simpa only [top_inf_eq] using Cosets.inverse_index ⊤ ι H.toSubgroup V vo hc
  simpa only [top_inf_eq] using Cosets.inverse_index ⊤ ι V H.toSubgroup H.isOpen vc

variable {R I : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    {t : ℕ} [Fact t.Prime] {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I}
    {U : Subgroup R} {V : LocalLevel t I}
local notation "G" => GroupAt ℚ_[t] I

theorem ArithmeticFiniteness.orbits (h : ArithmeticFiniteness (δ.prod τ))
    (op : IsOpen (U : Set R)) (V : LocalLevel t I) :
    Finite (Quotient (MulAction.orbitRel Γ (Label δ τ U V))) := by
  obtain ⟨S,cp,all⟩ := h.classes
  let W := U.prod V.group
  let _ : DiscreteTopology ((R × G) ⧸ W) := QuotientGroup.discreteTopology (op.prod V.property.1)
  let T := (QuotientGroup.mk : R × G → (R × G) ⧸ W) '' S
  have fin : Finite T := (cp.image QuotientGroup.continuous_mk).finite_of_discrete.to_subtype
  apply Finite.of_surjective (fun w : T =>
    Quotient.mk (MulAction.orbitRel Γ _) (⟨w.val⟩ : Label δ τ U V))
  intro q
  obtain ⟨z,rfl⟩ := Quotient.exists_rep q
  obtain ⟨r,g,rfl⟩ := label_rep z
  obtain ⟨γ,s,hs,e⟩ := all (r,g)
  refine ⟨⟨QuotientGroup.mk s,s,hs,rfl⟩,Eq.symm (Quotient.sound
    (MulAction.orbitRel_apply.mpr ⟨γ,?_⟩))⟩
  exact congrArg (fun x : R × G => (⟨QuotientGroup.mk x⟩ : Label δ τ U V)) e.symm

theorem ArithmeticFiniteness.stabilizer (h : ArithmeticFiniteness (δ.prod τ))
    (op : IsOpen (U : Set R)) (cp : IsCompact (U : Set R)) (z : Label δ τ U V) :
    Group.FG (MulAction.stabilizer Γ z) := by
  obtain ⟨r,g,rfl⟩ := label_rep z
  have e : MulAction.stabilizer Γ (label δ τ U V r g) =
      (U.prod V.group).comap ((MulAut.conj (r,g)⁻¹).toMonoidHom.comp (δ.prod τ)) := by
    ext γ
    rw [MulAction.mem_stabilizer_iff,eq_comm]
    have eq : ∀ x y : Label δ τ U V, x = y ↔ x.val = y.val := by
      rintro ⟨x⟩ ⟨y⟩
      simp
    rw [eq]
    change (QuotientGroup.mk (r,g) : (R × G) ⧸ U.prod V.group) =
      QuotientGroup.mk ((δ.prod τ) γ * (r,g)) ↔
      MulAut.conj (r,g)⁻¹ ((δ.prod τ) γ) ∈ U.prod V.group
    rw [QuotientGroup.eq,MulAut.conj_apply,inv_inv,mul_assoc]
  rw [e]
  exact h.fg _ (op.prod V.property.1) (cp.prod V.property.2) _

theorem ArithmeticFiniteness.finite (h : ArithmeticFiniteness (δ.prod τ))
    (op : IsOpen (U : Set R)) (cp : IsCompact (U : Set R)) (V : LocalLevel t I)
    (k : Type) [Field k] [Finite k] : Finite (DescentClasses Γ (Label δ τ U V) k) :=
  DescentClasses.finite (h.orbits op V) (fun q => h.stabilizer op cp q.out)

end
end ACSP.Picard.Sim.Ball.DoubleCosets

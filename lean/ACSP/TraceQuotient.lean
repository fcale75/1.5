import ACSP.PrimeMatch
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Simultaneous reductions of Galois representations

Take the quotient by the common kernel after reducing every matrix
entry modulo an open ideal. This quotient is finite by compactness,
even when the residue field is infinite.
-/
namespace ACSP.Hecke
open Matrix Filter Topology
noncomputable section
variable {Γ R I Q : Type} [Group Γ] [CommRing R]
    (ρ : I → Γ →* GL (Fin 2) R) (J : Ideal R)

def reduction : Γ →* (I → GL (Fin 2) (R ⧸ J)) :=
  MonoidHom.pi (fun i => (GeneralLinearGroup.map (Ideal.Quotient.mk J)).comp (ρ i))

theorem trace_conj {x y : Γ}
    (h : IsConj ((QuotientGroup.mk' (reduction ρ J).ker) x)
      ((QuotientGroup.mk' (reduction ρ J).ker) y)) (i : I) :
    (ρ i y).val.trace - (ρ i x).val.trace ∈ J := by
  let lift := QuotientGroup.lift (reduction ρ J).ker (reduction ρ J) le_rfl
  let proj := Pi.evalMonoidHom (fun _ : I => GL (Fin 2) (R ⧸ J)) i
  have hc := (proj.comp lift).map_isConj h
  let f := Ideal.Quotient.mk J
  change IsConj (GeneralLinearGroup.map f (ρ i x)) (GeneralLinearGroup.map f (ρ i y)) at hc
  have tr {a b : GL (Fin 2) (R ⧸ J)} (c : IsConj a b) : b.val.trace = a.val.trace := by
    obtain ⟨u,rfl⟩ := isConj_iff.mp c
    rw [Units.val_mul,trace_mul_comm,Units.val_mul,← Matrix.mul_assoc,
        ← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mul]
  apply Ideal.Quotient.eq.mp
  simpa only [trace_fin_two, GeneralLinearGroup.map_apply,map_add] using tr hc

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem reduction_open [Finite I] [TopologicalSpace R] [IsTopologicalRing R]
    (cont : ∀ i a b, Continuous (fun g => (ρ i g).val a b)) (op : IsOpen (J : Set R)) :
    IsOpen ((reduction ρ J).ker : Set Γ) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have near : ∀ᶠ g in 𝓝 (1:Γ), ∀ i a b, (ρ i g).val a b - (ρ i 1).val a b ∈ J := by
    simp only [eventually_all]
    intro i a b
    apply ((cont i a b).sub continuous_const).continuousAt.eventually (op.eventually_mem _)
    simp
  apply near.mono
  intro x hx
  change reduction ρ J x = 1
  rw [← map_one (reduction ρ J)]
  funext i
  apply Units.ext
  exact Matrix.ext fun a b => Ideal.Quotient.eq.mpr (hx i a b)

theorem frobenius_classes (frob : Q → Γ) (dense : Dense {x | ∃ q, IsConj x (frob q)})
    (N : Subgroup Γ) [N.Normal] (op : IsOpen (N : Set Γ)) (x : Γ ⧸ N) :
    ∃ q, IsConj x (QuotientGroup.mk' N (frob q)) := by
  have : DiscreteTopology (Γ ⧸ N) := QuotientGroup.discreteTopology op
  have openFiber : IsOpen (QuotientGroup.mk' N ⁻¹' {x}) :=
    (isOpen_discrete _).preimage QuotientGroup.continuous_mk
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective N x
  obtain ⟨y,hy,q,hq⟩ := dense.inter_open_nonempty _ openFiber ⟨g,hg⟩
  change QuotientGroup.mk' N y = x at hy
  exact ⟨q,hy ▸ (QuotientGroup.mk' N).map_isConj hq⟩

end
end ACSP.Hecke

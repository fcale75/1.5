import ACSP.SignedNeighborSum

/-! # One identity suffices for all powers of the principal translation -/
namespace ACSP.ClassSet
open DoubleCoset Module Hecke Matrix Picard
noncomputable section
variable {k I A T G : Type} [Field k] [CharP k 2] [Group A] [Group T] [Group G]
    {e : T →* A} {i : G →* T} {u : T} {Γ U : Subgroup A} {ε : A → Bool}
    {n : ℕ}
namespace OddShift

local notation "V" => Classes Γ U → k
local notation "P" => translate k Γ U (e u)
local notation "red" => reduce (RingHom.id k) Γ U

def Opposite (k : Type) [Field k] (e : T →* A) (i : G →* T) (u : T)
    (Γ U : Subgroup A) (ε : A → Bool) : Prop :=
  SumAt e i u ε true (fun v => reduce (RingHom.id k) Γ U v)
    (fun v => reduce (RingHom.id k) Γ U (translate k Γ U (e u) v - v))

variable (sgn : Sign e Γ ε) (apart : ∀ g, u*i g = i g*u)
    (ha : e u ∈ Subgroup.normalizer (U : Set A))

include sgn apart in
theorem shift_allowed : Allowed e i u ε false (e u) :=
  ⟨rfl,fun g => by rw [← map_mul,apart, map_mul],sgn.normOne u⟩

include sgn apart ha in
theorem Opposite.power (h : Opposite k e i u Γ U ε) (s : Bool) (m : ℕ) :
    SumAt e i u ε s (fun v : V => red v) (fun v => red ((P ^ m) v - v)) := by
  have base : SumAt e i u ε s (fun v : V => red v) (fun v => red (P v - v)) := by
    cases s
    · have one : Allowed e i u ε false 1 := by
        refine ⟨by simp,fun g => by simp,?_⟩
        simpa using sgn.normOne 1
      have p := ((shift_allowed sgn apart).single (fun v : V => red v)).add
        (one.single (fun v : V => red v))
      convert p using 1
      ext v x
      rw [map_sub,reduce_translate _ ha,Pi.sub_apply,CharTwo.sub_eq_add]
      simp [right]
    · exact h
  induction m with
  | zero =>
    simp only [pow_zero,Module.End.one_apply,sub_self,map_zero]
    exact SumAt.zero _
  | succ m ih =>
    have p := ((shift_allowed sgn apart).single _).comp ih sgn
    rw [Bool.false_xor] at p
    convert p.add base using 1
    funext v
    rw [Pi.add_apply,← reduce_translate _ ha,← map_add,map_sub P,pow_succ',Module.End.mul_apply,
      sub_add_sub_cancel]

include sgn apart ha in
theorem Opposite.symmetric (h : Opposite k e i u Γ U ε) (s : Bool) (l m : ℕ) :
    SumAt e i u ε s (fun v : V => red v) (fun v => red ((P ^ l + P ^ m) v)) := by
  convert (h.power sgn apart ha s l).add (h.power sgn apart ha s m) using 1
  funext v
  rw [Pi.add_apply,← map_add,LinearMap.add_apply]
  congr 1
  funext x
  rw [Pi.add_apply,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,CharTwo.sub_eq_add,CharTwo.sub_eq_add,
    add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]

end OddShift
end
end ACSP.ClassSet

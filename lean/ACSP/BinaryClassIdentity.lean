import ACSP.OddShiftCriterion

/-! # A binary translation identity on a double quotient

For every x the multiset of classes [x d] for d in S must equal
[x a] + [x] modulo two. This condition uses no coefficient extension. -/
namespace ACSP.ClassSet
open DoubleCoset Module Hecke Matrix Picard
noncomputable section
variable {k I A T G : Type} [Field k] [CharP k 2] [Group A] [Group T] [Group G]
    {e : T →* A} {i : G →* T} {u : T} {Γ U : Subgroup A} {ε : A → Bool}
    {n : ℕ}
namespace OddShift

def Binary (Γ U : Subgroup A) (a : A) (S : Finset A) : Prop :=
  ∀ (f : Classes Γ U → ZMod 2) (x : A),
    ∑ d ∈ S, f (mk Γ U (x*d)) = f (mk Γ U (x*a)) + f (mk Γ U x)

variable {a : A} {S : Finset A}

theorem Binary.extend [Finite (Classes Γ U)] (h : Binary Γ U a S)
    (f : Classes Γ U → k) (x : A) :
    ∑ d ∈ S, f (mk Γ U (x*d)) = f (mk Γ U (x*a)) + f (mk Γ U x) := by
  classical
  let _ := Fintype.ofFinite (Classes Γ U)
  let φ := ZMod.castHom (dvd_refl 2) k
  let δ (j c : Classes Γ U) : ZMod 2 := if j = c then 1 else 0
  have expand (c : Classes Γ U) : f c = ∑ j, φ (δ j c) * f j := by simp [δ]
  conv_lhs => enter [2,d]; rw [expand]
  rw [expand (mk Γ U (x*a)),expand (mk Γ U x)]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Finset.sum_mul,← map_sum,h,map_add,add_mul]

theorem binary_iff (k : Type) [Field k] [CharP k 2] [Finite (Classes Γ U)]
    (ha : a ∈ Subgroup.normalizer (U : Set A)) :
    Binary Γ U a S ↔ ∀ v, neighbors k S (reduce (RingHom.id k) Γ U v) =
      reduce (RingHom.id k) Γ U (translate k Γ U a v - v) := by
  let φ := ZMod.castHom (dvd_refl 2) k
  constructor
  · intro h v
    funext x
    change ∑ d ∈ S, v (mk Γ U (x*d)) = translate k Γ U a v (mk Γ U x) - v (mk Γ U x)
    rw [translate_apply ha,CharTwo.sub_eq_add]
    exact h.extend v x
  intro h v x
  apply φ.injective
  rw [map_sum,map_add]
  let f := φ ∘ v
  have eq := congrFun (h f) x
  change ∑ d ∈ S, f (mk Γ U (x*d)) = translate k Γ U a f (mk Γ U x) - f (mk Γ U x) at eq
  rw [translate_apply ha,CharTwo.sub_eq_add] at eq
  exact eq

end OddShift
end
end ACSP.ClassSet

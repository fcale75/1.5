import ACSP.SignedElimination
import ACSP.OddShiftArithmetic

/-! # A single identity in characteristic two is equivalent to the arithmetic input

On a finite class set, the difference of a principal translation and
the identity must be a sum of translations of negative sign commuting
with that principal translation and with the split subgroup. -/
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

variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

set_option maxHeartbeats 1600000 in
theorem Opposite.of_arithmetic [Finite (Classes Γ U)]
    (arith : Arithmetic k e i u Γ U ε) (sgn : Sign e Γ ε) (apart : ∀ g, u*i g = i g*u)
    (ha : e u ∈ Subgroup.normalizer (U : Set A)) :
    Opposite k e i u Γ U ε := by
  classical
  obtain ⟨R,K,L,Q,I,W,_,_,_,_,_,_,_,_,_,_,σ,π,S,sign,D,U₀,basis,
    surj,compat,depth,away,awayP,same,dual,primes⟩ := arith
  let _ := Fintype.ofFinite (Classes Γ U)
  let B := Pi.basisFun k (Classes Γ U)
  let X := fun j => red (B j)
  have inv (j) (γ) (hγ : γ ∈ Γ) (w) (hw : w ∈ U) (x : A) :
      X j (γ*x*w) = X j x := by
    exact congrArg (B j) (DoubleCoset.eq.mpr ⟨γ,hγ,w,hw,rfl⟩).symm
  choose f lift using fun j => surj (X j) (inv j)
  let v := fun j => U₀ (f j) - f j
  have eq (j) : π (v j) = right k (e u) (X j) - X j := by
    unfold v
    rw [map_sub,compat,lift]
  have start : SumAt e i u ε false X (fun j => π (v j)) := by
    have one : Allowed e i u ε false 1 :=
      ⟨by simp,fun _ => by simp,by simpa using sgn.normOne 1⟩
    convert ((shift_allowed sgn apart).single X).add (one.single X) using 1
    ext j x
    rw [eq,Pi.sub_apply,CharTwo.sub_eq_add]
    simp [right]
  have support (q : Q) (d) (hd : d ∈ S q) : Allowed e i u ε (sign q) d :=
    ⟨away q d hd,fun g => awayP q g d hd,same q d hd⟩
  have detect (l : I) (moved : ∃ j, D.coord l (v j) ≠ 0) :
      ∃ q, σ (D.eig l q) ≠ 0 := by
    by_contra! zero
    have fixed := depth l (fun w => by
      obtain ⟨q,h⟩ := D.frobenius l w
      exact Inertia.scalar_of_odd_order σ _ (h.symm.trans (zero q)) (D.odd l w))
    obtain ⟨j,nz⟩ := moved
    apply nz
    unfold v
    rw [map_sub,fixed,sub_self]
  obtain ⟨M,supp,agree⟩ := eliminate D basis dual primes support sgn v X start detect
  refine ⟨M,supp,?_⟩
  have h : (neighbors k M).comp red = (red).comp (P - LinearMap.id) := by
    apply B.ext
    intro j
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
      map_sub,reduce_translate _ ha]
    exact (agree j).trans (eq j)
  exact fun v => DFunLike.congr_fun h v

theorem opposite_iff [IsAlgClosed k] [Finite (Classes Γ U)]
    (sgn : Sign e Γ ε) (apart : ∀ g, u*i g = i g*u)
    (ha : e u ∈ Subgroup.normalizer (U : Set A)) (odd : Odd n) (hn : (e u)^n ∈ U) :
    Opposite k e i u Γ U ε ↔ Arithmetic k e i u Γ U ε :=
  ⟨fun h => h.arithmetic sgn apart ha odd hn,fun h => Opposite.of_arithmetic h sgn apart ha⟩

end OddShift
end
end ACSP.ClassSet

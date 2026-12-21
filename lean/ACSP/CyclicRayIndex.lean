import ACSP.TameRayLevel
import ACSP.WildCyclicQuotient
import ACSP.SmallCircle
import ACSP.AdeleBlocks

/-! # The index needed from the first inequality for cyclic extensions

Take finite ideles modulo principal elements, d-th powers, units at
unramified places and the full groups at the two split places over 2.
For a cyclic extension of degree d these elements are local norms
modulo principal elements. No information about Frobenius is needed.
-/
namespace ACSP.TwoLines.SplitPlaces
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic FiniteIdeles
open Hermitian LocalGroups
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 E)
local notation "Ad" => 𝔸ᶠ[E]ˣ
local notation "U" => ℤ_[p]ˣ
variable (P : SplitPlaces E p) (V : OpenSubgroup (𝔸ᶠ[E]ˣ))
local notation "ψ" => P.φ.comp P.σ.toRingHom

/-- Allow arbitrary components above 2 at the specified split pair,
units elsewhere except for the designated ramified places. -/
def outsideUnits : Subgroup Ad where
  carrier := {y | component P.t y = 1 ∧ component P.t' y = 1 ∧
    (∀ r ∈ P.S, component r y = 1) ∧
    (∀ r : Pl, r ≠ P.v → r ≠ P.v' → val r y = 1)}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨a,b,c,d⟩ ⟨e,f,g,h⟩
    exact ⟨by rw [map_mul,a,e,one_mul],by rw [map_mul,b,f,one_mul],
      fun r hr => by rw [map_mul,c r hr,g r hr,one_mul],
      fun r hr ht => by rw [map_mul,d r hr ht,h r hr ht,one_mul]⟩
  inv_mem' := by
    rintro x ⟨a,b,c,d⟩
    exact ⟨by rw [map_inv,a,inv_one],by rw [map_inv,b,inv_one],
      fun r hr => by rw [map_inv,c r hr,inv_one],
      fun r hr ht => by rw [map_inv,d r hr ht,inv_one]⟩

def ray (d : ℕ) : Subgroup Ad :=
  ((data E).δ.range ⊔ (powMonoidHom d : Ad →* Ad).range ⊔ P.outsideUnits).topologicalClosure

theorem norm_over {H : Subgroup Ad} (op : IsOpen (H : Set Ad)) (n : ℕ)
    (le : P.ray (p^n) ≤ H) : P.NormConditions H := by
  have sub : (data E).δ.range ⊔ (powMonoidHom (p^n) : Ad →* Ad).range ⊔ P.outsideUnits ≤ H :=
    (Subgroup.le_topologicalClosure _).trans le
  exact ⟨op,(le_sup_of_le_left le_sup_left).trans sub,
    ⟨n,fun x => ((le_sup_of_le_left le_sup_right).trans sub) ⟨x,rfl⟩⟩,
    fun y a b c d => (le_sup_right.trans sub) ⟨a,b,c,d⟩⟩

theorem ray_decreasing {i j : ℕ} (le : i ≤ j) : P.ray (p^j) ≤ P.ray (p^i) := by
  apply Subgroup.topologicalClosure_mono
  refine sup_le_sup (sup_le_sup le_rfl ?_) le_rfl
  obtain ⟨m,hm⟩ := pow_dvd_pow p le
  rintro _ ⟨x,rfl⟩
  exact ⟨x^m,by change (x^m)^(p^i) = x^(p^j); rw [hm,mul_comm,pow_mul]⟩

theorem ray_separate {H : Subgroup Ad} (cl : IsClosed (H : Set Ad))
    {x : Ad} (out : x ∉ H) :
    ∃ J : Subgroup Ad, IsOpen (J : Set Ad) ∧ H ≤ J ∧ x ∉ J := by
  have := separated E
  have := Picard.Sim.Away.disconnected E
  have := Picard.Sim.Away.units_td 𝔸ᶠ[E]
  have op : IsOpen {y : Ad | x / y ∉ H} := cl.isOpen_compl.preimage
    (show Continuous fun y : Ad => x / y from continuous_const.div' continuous_id)
  obtain ⟨W,w,ok⟩ := Kernel.open_inside (integral E).units (open_units E)
    (integral_units E) op (show x / 1 ∉ H by simpa using out)
  refine ⟨H ⊔ W,Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset (w.mem_nhds W.one_mem) (show W ≤ H ⊔ W from le_sup_right)),le_sup_left,?_⟩
  intro mem
  obtain ⟨a,ha,b,hb,e⟩ := Subgroup.mem_sup.mp mem
  apply ok hb
  rw [← e,mul_div_cancel_right]
  exact ha

theorem finite_of_diagonal {H : Subgroup Ad} (op : IsOpen (H : Set Ad))
    (diag : (data E).δ.range ≤ H) : H.FiniteIndex := by
  let W : OpenSubgroup Ad := ⟨H,op⟩
  have fi := fixed_index W
  exact Subgroup.finiteIndex_of_le (sup_le diag (show W.toSubgroup ⊓ (integral E).units ≤ H
    from inf_le_left))

/-- A single finite quotient suffices at every sufficiently large exponent. -/
theorem stabilization (odd : p ≠ 2) (inv : Function.Involutive P.σ) :
    ∃ m : ℕ, IsOpen (P.ray (p^m) : Set Ad) ∧ ∀ n ≥ m, P.ray (p^n) = P.ray (p^m) := by
  obtain ⟨b,bd⟩ := P.norm_bound odd inv
  let A := {d : ℕ | ∃ (m : ℕ) (H : Subgroup Ad), IsOpen (H : Set Ad) ∧ P.ray (p^m) ≤ H ∧ H.index = d}
  have non : A.Nonempty := ⟨_,0,⊤,by simp,le_top,rfl⟩
  have fin : A.Finite := (Set.finite_Iic b).subset (by
    rintro _ ⟨m,H,op,le,rfl⟩
    exact bd _ (P.norm_over op m le))
  obtain ⟨m,H,op,le,card⟩ := non.csSup_mem fin
  have eq (n : ℕ) (ge : m ≤ n) : P.ray (p^n) = H := by
    have sub := (P.ray_decreasing ge).trans le
    refine le_antisymm sub fun x hx => ?_
    by_contra out
    obtain ⟨J,oj,inc,miss⟩ := ray_separate (H := P.ray (p^n))
      (Subgroup.isClosed_topologicalClosure _) out
    have o : IsOpen (↑(H ⊓ J) : Set Ad) := op.inter oj
    have k := P.norm_over o n (le_inf sub inc)
    have := finite_of_diagonal o k.principal
    have lt : H ⊓ J < H := lt_of_le_not_ge inf_le_left (fun h => miss (h hx).2)
    have large := Subgroup.index_strictAnti lt
    rw [card] at large
    exact large.not_ge (le_csSup fin.bddAbove (show (H ⊓ J).index ∈ A from
      ⟨n,H ⊓ J,o,le_inf sub inc,rfl⟩))
  exact ⟨m,by rw [eq m le_rfl]; exact op,fun n ge => (eq n ge).trans (eq m le_rfl).symm⟩

theorem ray_open (odd : p ≠ 2) (inv : Function.Involutive P.σ) (n : ℕ) :
    IsOpen (P.ray (p^n) : Set Ad) := by
  obtain ⟨m,op,eq⟩ := P.stabilization odd inv
  have le := P.ray_decreasing (le_max_right m n)
  rw [eq _ (le_max_left m n)] at le
  exact Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    (op.mem_nhds (P.ray (p^m)).one_mem) le)

theorem ray_index (odd : p ≠ 2) (inv : Function.Involutive P.σ) :
    ∃ B : ℕ, ∀ n : ℕ, (P.ray (p^n)).index ≤ B := by
  obtain ⟨d,bd⟩ := P.norm_bound odd inv
  exact ⟨d,fun n => bd _ (P.norm_over (P.ray_open odd inv n) n le_rfl)⟩

/-- An open norm subgroup of index at least d, with the elementary
local containments, suffices for the required lower bound. -/
theorem lower_of_norm (odd : p ≠ 2) (inv : Function.Involutive P.σ) (n : ℕ) {H : Subgroup Ad}
    (op : IsOpen (H : Set Ad)) (deg : p^n ≤ H.index)
    (diagonal : (data E).δ.range ≤ H) (power : ∀ x : Ad, x^(p^n) ∈ H)
    (localNorm : P.outsideUnits ≤ H) : p^n ≤ (P.ray (p^n)).index := by
  have o := P.ray_open odd inv n
  have := finite_of_diagonal o (P.norm_over o n le_rfl).principal
  have le : P.ray (p^n) ≤ H := by
    refine Subgroup.topologicalClosure_minimal _ ?_ (H.isClosed_of_isOpen op)
    exact sup_le (sup_le diagonal (by rintro _ ⟨x,rfl⟩; exact power x)) localNorm
  exact deg.trans (Subgroup.index_antitone le)

end
end ACSP.TwoLines.SplitPlaces

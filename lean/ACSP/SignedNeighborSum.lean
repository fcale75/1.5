import ACSP.OddShiftBasis

/-! # Sums of translates with specified sign in characteristic two

The same finite set of translates is used on every member of the family X.
Repeated translates cancel in pairs. -/
namespace ACSP.ClassSet
open DoubleCoset Module Hecke Matrix Picard
noncomputable section
variable {k I A T G : Type} [Field k] [CharP k 2] [Group A] [Group T] [Group G]
    {e : T →* A} {i : G →* T} {u : T} {Γ U : Subgroup A} {ε : A → Bool}
    {n : ℕ}
namespace OddShift

variable {J : Type} {X Y Z : J → A → k} {s t : Bool} {d : A}

structure Allowed (e : T →* A) (i : G →* T) (u : T) (ε : A → Bool)
    (s : Bool) (d : A) : Prop where
  unit : d * e u = e u * d
  split : ∀ g, d * e (i g) = e (i g) * d
  sign : ε d = s

def SumAt (e : T →* A) (i : G →* T) (u : T) (ε : A → Bool)
    (s : Bool) (X Y : J → A → k) : Prop :=
  ∃ S : Finset A, (∀ d ∈ S, Allowed e i u ε s d) ∧ ∀ j, neighbors k S (X j) = Y j

theorem Allowed.mul {a b : A} (ha : Allowed e i u ε s a)
    (hb : Allowed e i u ε t b) (sgn : Sign e Γ ε) :
    Allowed e i u ε (s ^^ t) (a*b) :=
  ⟨(Commute.mul_left ha.unit hb.unit).eq,fun g => (Commute.mul_left (ha.split g) (hb.split g)).eq,
    by rw [sgn.mul,ha.sign,hb.sign]⟩

omit [CharP k 2] in
theorem SumAt.zero (X : J → A → k) : SumAt e i u ε s X 0 :=
  ⟨∅,by simp,fun j => by ext; simp [neighbors]⟩

omit [CharP k 2] in
theorem Allowed.single (h : Allowed e i u ε s d) (X : J → A → k) :
    SumAt e i u ε s X (fun j => right k d (X j)) := by
  refine ⟨{d},by simpa,fun j => ?_⟩
  ext x
  simp [neighbors,right]

theorem SumAt.add (p : SumAt e i u ε s X Y) (q : SumAt e i u ε s X Z) :
    SumAt e i u ε s X (Y + Z) := by
  obtain ⟨S,hs,h⟩ := p
  obtain ⟨V,hv,v⟩ := q
  obtain ⟨W,sub,eq⟩ := parity_sum k (S.disjSum V) (Sum.elim id id)
  refine ⟨W,?_,fun j => ?_⟩
  · intro d hd
    obtain ⟨a,ha,rfl⟩ := sub d hd
    cases a with
    | inl a => exact hs a (by simpa using ha)
    | inr a => exact hv a (by simpa using ha)
  rw [Pi.add_apply,← h,← v]
  ext x
  simpa [neighbors,Finset.sum_disjSum] using eq (fun y => X j (x*y))

theorem SumAt.comp (p : SumAt e i u ε s Y Z) (q : SumAt e i u ε t X Y)
    (sgn : Sign e Γ ε) : SumAt e i u ε (s ^^ t) X Z := by
  obtain ⟨S,hs,h⟩ := p
  obtain ⟨V,hv,v⟩ := q
  obtain ⟨W,sub,eq⟩ := parity_sum k (S ×ˢ V) (fun a => a.1 * a.2)
  refine ⟨W,?_,fun j => ?_⟩
  · intro d hd
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := sub d hd
    exact (hs a (Finset.mem_product.mp ha).1).mul (hv b (Finset.mem_product.mp ha).2) sgn
  rw [← h,← v]
  ext x
  simpa [neighbors,Finset.sum_product,mul_assoc] using eq (fun y => X j (x*y))

end OddShift
end
end ACSP.ClassSet

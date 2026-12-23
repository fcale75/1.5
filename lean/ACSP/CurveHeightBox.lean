import ACSP.CurveHeightKernel

/-! # A quadratic bound uniform over a box of linear combinations -/
namespace ACSP.Inversion.HamiltonCurve.Abscissa
open WeierstrassCurve Polynomial Filter
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

variable {f : AddMonoid.End (Points k)} {n : ℕ}

omit [CharP k 2] in
theorem BoundedX.negate (h : BoundedX f n) : BoundedX (-f) n := by
  rcases h with e|⟨a,b,r,nb,l,q⟩
  · exact .inl (by rw [e,neg_zero])
  refine .inr ⟨a,b,?_,nb,l,q⟩
  filter_upwards [r] with x hx
  intro y hy
  obtain ⟨c,hc,u,v⟩ := hx y hy
  let P := Affine.Point.some x y hy
  change Represents (-(f P)) _ _
  exact ⟨c,hc,by rw [(neg _).1]; exact u,by rw [(neg _).2]; exact v⟩

omit [CharP k 2] in
theorem RationalX.bounded (r : RationalX f) : ∃ n, BoundedX f n := by
  by_cases z : f = 0
  · exact ⟨0,.inl z⟩
  obtain ⟨a,b,e,_,_,nb⟩ := r z
  exact ⟨_,.inr ⟨a,b,e,nb,le_max_left _ _,le_max_right _ _⟩⟩

variable [IsAlgClosed k] (S : Subring (AddMonoid.End (Points k)))
    (rat : ∀ x : S, RationalX x.val)
include rat

theorem sum_height {J : Type} (x : J → S) (s : Finset J) (h : ∀ i, BoundedX (x i).val n) :
    BoundedX (∑ i ∈ s, x i : S).val (4^s.card*n) := by
  induction s using Finset.induction_on with
  | empty =>
    left
    rw [Finset.sum_empty]
    rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,pow_succ]
    have e : RationalX ((x i).val + (∑ j ∈ s, x j : S).val) := rat (x i + ∑ j ∈ s, x j)
    apply ((h i).add ih e).mono
    have pos : 1 ≤ 4^s.card := Nat.one_le_pow _ _ (by decide)
    nlinarith

theorem box_height (x : Fin 5 → S) :
    ∃ C : ℕ, ∀ (L : ℕ) (a b : Fin 5 → Fin L),
      BoundedX ((∑ i, (a i).val • x i) - (∑ i, (b i).val • x i) : S).val (C*L^2) := by
  choose N h using fun i => (rat (x i)).bounded
  let M := Finset.univ.sup N
  refine ⟨4^6*M,fun L a b => ?_⟩
  have each (c : Fin 5 → Fin L) (i : Fin 5) : BoundedX ((c i).val • x i : S).val (L^2*M) := by
    have e := rat ((c i).val • x i)
    have eq : ((c i).val • x i : S).val = (c i).val • (x i).val :=
      map_nsmul S.subtype (c i).val (x i)
    rw [eq] at e ⊢
    exact ((h i).multiple _ e).mono (Nat.mul_le_mul
      (Nat.pow_le_pow_left (c i).isLt.le _) (Finset.le_sup (Finset.mem_univ i)))
  rw [sub_eq_add_neg]
  have w := sum_height S rat _ Finset.univ (each a)
  have z := sum_height S rat _ Finset.univ (each b)
  have full := w.add z.negate (rat ((∑ i, (a i).val • x i) + -(∑ i, (b i).val • x i)))
  apply full.mono
  rw [Finset.card_univ,Fintype.card_fin]
  exact le_of_eq (by ring)

end
end ACSP.Inversion.HamiltonCurve.Abscissa

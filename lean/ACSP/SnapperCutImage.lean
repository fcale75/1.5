import ACSP.SnapperAvoidance

/-! # Cutting a proper closed subset by at most d sections -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order MonObj
open Inversion.ProjectivePair Cech Cech.LocalFrameMap PicardSystem
noncomputable section
set_option maxHeartbeats 2400000
open scoped ENat
variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "o" => IsLocalRing.closedPoint k
variable {A : Type} [AddCommGroup A] (P : PicardSystem X.left A)
attribute [local instance] PicardProducts.c PicardProducts.a

variable {P} {a : A} (avoid : avoids P a)

include avoid in
omit [IsAlgClosed k] [GrpObj X] [AlgebraicGeometry.IsIntegral X.left] in
theorem cut_closed (s : Set X.left) (hs : IsClosed s)
    (n : ℕ) (h : ∀ x ∈ s, (n : ℕ∞) ≤ coheight x) :
    ∃ U : X.left.Opens, cuts P a U ∧
      ∀ x ∈ s, x ∉ U → ((n+1 : ℕ) : ℕ∞) ≤ coheight x := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := {}
  obtain ⟨I,fi,y,mem,cov⟩ := generic_family _ hs
  obtain ⟨U,c,hy⟩ := avoid y
  refine ⟨U,c,fun x hx miss => ?_⟩
  obtain ⟨i,hi⟩ := cov x hx
  have lt : x < y i := ⟨hi,fun le => miss
    ((Scheme.le_iff_specializes.mp le).mem_open U.isOpen (hy i))⟩
  rw [Nat.cast_add,Nat.cast_one]
  exact (add_le_add_left (h _ (mem i)) _).trans (coheight_add_one_le lt)

include avoid in
omit [AlgebraicGeometry.IsIntegral X.left] in
theorem cut_list (r n : ℕ) (s : Set X.left) (hs : IsClosed s)
    (h : ∀ x ∈ s, (n : ℕ∞) ≤ coheight x) (hi : FiniteDegree.numericalDimension X < n+r) :
    ∃ l : List X.left.Opens, l.length = r ∧ (∀ U ∈ l, cuts P a U) ∧
      ∀ x ∈ s, ∃ U ∈ l, x ∈ U := by
  induction r generalizing n s with
  | zero =>
    refine ⟨[],rfl,by simp,fun x hx => ?_⟩
    have e := coheight_le_krullDim x
    rw [FiniteDegree.dimension_eq X] at e
    have le : coheight x ≤ (FiniteDegree.numericalDimension X : ℕ∞) := WithBot.coe_le_coe.mp e
    have t : n ≤ FiniteDegree.numericalDimension X := by exact_mod_cast (h x hx).trans le
    omega
  | succ r ih =>
    obtain ⟨U,c,e⟩ := cut_closed avoid s hs n h
    obtain ⟨l,len,cut,cov⟩ := ih (n+1) (s ∩ (U : Set X.left)ᶜ)
      (hs.inter U.isOpen.isClosed_compl) (fun x hx => e x hx.1 hx.2) (by omega)
    refine ⟨U::l,by rw [List.length_cons,len],?_,?_⟩
    · intro V hv
      rcases List.mem_cons.mp hv with rfl|m
      · exact c
      · exact cut V m
    · intro x hx
      by_cases m : x ∈ U
      · exact ⟨U,List.mem_cons_self,m⟩
      obtain ⟨V,v,w⟩ := cov x ⟨hx,m⟩
      exact ⟨V,List.mem_cons_of_mem _ v,w⟩

include avoid in
theorem cut_proper (s : Set X.left) (hs : IsClosed s) (miss : (⊤ : X.left) ∉ s) :
    ∃ l : List X.left.Opens, l.length = FiniteDegree.numericalDimension X ∧
      (∀ U ∈ l, cuts P a U) ∧ ∀ x ∈ s, ∃ U ∈ l, x ∈ U := by
  apply cut_list avoid _ 1 s hs _ (by omega)
  intro x hx
  have lt : x < ⊤ := lt_of_le_not_ge le_top (fun le => by
    have eq : x = ⊤ := ((Scheme.le_iff_specializes.mp le).antisymm
      (Scheme.le_iff_specializes.mp le_top)).eq
    exact miss (eq ▸ hx))
  simpa using coheight_add_one_le lt

end
end ACSP.Polarization.Snapper

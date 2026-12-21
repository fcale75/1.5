import ACSP.DivisionReciprocity

/-!
# Reduction of two characters differing by a cyclotomic twist

If the eigenvalues are a and ac, then c times the trace squared
is (1+c)² times the determinant. The identity is integral whenever
the characteristic polynomial and c are integral. In particular
the trace vanishes on reduction when c is 1 modulo two, without
choosing a basis adapted to either character in the integral lattice.
-/
namespace ACSP.TwoLines
open Matrix OddDivision
open scoped Matrix
noncomputable section

variable {k K W : Type} [Field k] [CharP k 2] [NormedField K] [IsUltrametricDist K]
    [Group W]

theorem trace_twist (σ : order K →+* k) (A : GL (Fin 2) (order K))
    (a : K) (c : order K) (cong : 2 ∣ c-1)
    (tr : A.val.trace.val = a + a*c.val) (det : A.val.det.val = a * (a*c.val)) :
    (GeneralLinearGroup.map σ A).val.trace = 0 := by
  have eq : c * A.val.trace^2 = (1+c)^2 * A.val.det := by
    apply Subtype.ext
    rw [Subring.coe_mul,Subring.coe_pow,Subring.coe_mul,Subring.coe_pow,Subring.coe_add,
      Subring.coe_one,tr,det]
    ring
  have one : σ c = 1 := by
    obtain ⟨b,h⟩ := cong
    rw [← sub_eq_zero,← map_one σ,← map_sub,h,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul]
  have e := congrArg σ eq
  rw [map_mul,map_pow,map_mul,map_pow,map_add,map_one,one,one_mul,CharTwo.add_self_eq_zero,
    zero_pow (by decide : 2 ≠ 0),zero_mul] at e
  have h : σ A.val.trace = 0 := sq_eq_zero_iff.mp e
  simpa only [trace_fin_two,map_add,GeneralLinearGroup.map_apply] using h

def TwistedPair (ρ : W →* GL (Fin 2) (order K)) : Prop :=
  ∃ (α : W →* Kˣ) (c : W →* (order K)ˣ),
    (∀ g, 2 ∣ (c g).val - 1) ∧
    ∀ g, (ρ g).val.trace.val = (α g).val + (α g).val * (c g).val.val ∧
      (ρ g).val.det.val = (α g).val * ((α g).val * (c g).val.val)

end
end ACSP.TwoLines

namespace ACSP.Balls
open ClassSet Sp.Line Matrix OddDivision Picard Filter TwoLines
open scoped Matrix
noncomputable section
variable {A T k G Q J K N : Type} [Group A] [Group T] [Field k] [Group G] [Group K]
    [CommGroup N] [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace A]
    [IsTopologicalGroup A] {Δ : Subgroup T} {Γ : Subgroup A} {e : T →* A}
    {frob : Q → G} {ν : A →* N}
    {P : Q → Type} [∀ q, NontriviallyNormedField (P q)] [∀ q, CharZero (P q)]
    [∀ q, ProperSpace (P q)] [∀ q, TotallyDisconnectedSpace (P q)]
    {Y : J → Type} [∀ l, Group (Y l)]
variable {W Z : Submodule k (T → k)} {j : K →* T} {supp : Subgroup T}
    {v : J → OddPlace T k Δ} {m : J → ℕ} {z : T → k} {t : J}
    {D : ∀ q, Local k T (P q)} {good : Set Q} {R : Subgroup G}
    {loc : ∀ l, Y l →* G} {wild : ∀ l, Subgroup (Y l)}


variable {Y₂ : Type} [Group Y₂]

def ClassicalLevel.DivisionComparison (F : ClassicalLevel e ν Γ Δ v t m z frob D good R loc wild)
    (r : Y₂ →* G) : Prop :=
  ∀ i, (∀ l, ∃ X g, (v l).Level (m l) X g ∧
    ClassSet.translate F.H.K Γ F.U (e ((v l).i g)) (F.H.B i) ≠ F.H.B i) →
    TwistedPair ((F.H.ρ i).comp r)

omit [IsTopologicalGroup A] in
theorem ClassicalLevel.DivisionComparison.residual [CharP k 2]
    {F : ClassicalLevel e ν Γ Δ v t m z frob D good R loc wild} {r : Y₂ →* G}
    (comp : F.DivisionComparison r) : F.Comparison (TraceZero r) := by
  intro i moved _ g
  obtain ⟨α,c,cong,eq⟩ := comp i moved
  exact trace_twist F.H.σ _ _ _ (cong g) (eq g).1 (eq g).2

end
end ACSP.Balls

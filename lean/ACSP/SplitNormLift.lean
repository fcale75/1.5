import ACSP.SplitNormComparison

/-! # Killing the nonscalar constituents modulo functions of the norm

Keep the lift integral throughout. Only the expression for its left
differences is expanded in characteristic zero.
-/
namespace ACSP.ClassSet
open DoubleCoset Hecke OddDivision Module
noncomputable section
variable {A T K k I Q : Type} [Group A] [Group T]
    [NormedField K] [IsUltrametricDist K] [CharZero K]
    [Field k] [CharP k 2] {Γ U : Subgroup A}
    {e : T →* A} {P : GaloisFamily K I Q} {S : Q → Finset A}
local notation "C" => Classes Γ U
local notation "R" => order K
local notation "ι" => algebraMap (order K) K

variable [Fintype I] {B : I → Classes Γ U → K}

def Expansion (e : T →* A) (B : I → Classes Γ U → K)
    (w : C → R) (a : I → K) : Prop :=
  ∀ t, classDiff Γ U K (e t) (coefficients ι w) =
    ∑ i, a i • classDiff Γ U K (e t) (B i)

omit [CharZero K] in
theorem Expansion.step {w : C → R} {a : I → K} (h : Expansion (Γ := Γ) (U := U) e B w a)
    (eig : EigenModNorm (Γ := Γ) (U := U) e P S B) (q : Q)
    (rep : Representatives U (S q)) (l : I) :
    Expansion (Γ := Γ) (U := U) e B (P.eig l q • w - hecke (R) Γ U (S q) w)
      (fun i => ((P.eig l q).val - (P.eig i q).val) * a i) := by
  intro t
  rw [map_sub,map_smulₛₗ,coefficients_hecke,map_sub,map_smul,
    classDiff_hecke rep,h,Finset.smul_sum,map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [map_smul,← classDiff_hecke rep,eig i q t,sub_mul,sub_smul,mul_smul,mul_smul,
    smul_comm (a i)]
  rfl

theorem EigenModNorm.filter (σ : R →+* k) (rep : ∀ q, Representatives U (S q))
    (B : Basis I K (C → K)) (eig : EigenModNorm (Γ := Γ) (U := U) e P S B)
    (u : (A → k) →ₗ[k] A → k)
    (comm : ∀ q z, neighbors k (S q) (u z) = u (neighbors k (S q) z))
    (v : C → R) (kill : ∀ q, u (neighbors k (S q) (reduce σ Γ U v)) = 0) :
    ∃ (w : C → R) (b : k) (a : I → K), b ≠ 0 ∧
      u (reduce σ Γ U w) = b • u (reduce σ Γ U v) ∧
      Expansion (Γ := Γ) (U := U) e B w a ∧ ∀ i, ¬P.Scalar i → a i = 0 := by
  classical
  have build (J : Finset I) : ∃ (w : C → R) (b : k) (a : I → K), b ≠ 0 ∧
      u (reduce σ Γ U w) = b • u (reduce σ Γ U v) ∧
      Expansion (Γ := Γ) (U := U) e B w a ∧ ∀ i ∈ J, ¬P.Scalar i → a i = 0 := by
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨v,1,B.repr (coefficients ι v),one_ne_zero,(one_smul k _).symm,?_,by simp⟩
      intro t
      have eq := congrArg (classDiff Γ U K (e t)) (B.sum_repr (coefficients ι v))
      simpa only [map_sum,map_smul] using eq.symm
    | @insert i J _ ih =>
      obtain ⟨w,b,a,nb,eq,exp,van⟩ := ih
      by_cases sc : P.Scalar i
      · refine ⟨w,b,a,nb,eq,exp,fun j hj ns => van j ?_ ns⟩
        exact (Finset.mem_insert.mp hj).resolve_left (fun e => ns (e.symm ▸ sc))
      have nz : ¬∀ q, σ (P.eig i q) = 0 := by
        intro zero
        apply sc
        intro z
        obtain ⟨q,hq⟩ := P.hit σ i z
        exact Inertia.scalar_of_odd_order σ _ (hq.symm.trans (zero q)) (P.order_odd i z)
      obtain ⟨q,hq⟩ := not_forall.mp nz
      refine ⟨_,σ (P.eig i q)*b,_,mul_ne_zero hq nb,?_,exp.step eig q (rep q) i,?_⟩
      · rw [map_sub,map_smulₛₗ,reduce_hecke σ (rep q),map_sub,map_smul,← comm,eq,
          map_smul,comm,kill,smul_zero,sub_zero,mul_smul]
      intro j hj ns
      rcases Finset.mem_insert.mp hj with rfl|mem
      · rw [sub_self,zero_mul]
      rw [van j mem ns,mul_zero]
  obtain ⟨w,b,a,nb,eq,exp,van⟩ := build Finset.univ
  exact ⟨w,b,a,nb,eq,exp,fun i => van i (Finset.mem_univ i)⟩

end
end ACSP.ClassSet

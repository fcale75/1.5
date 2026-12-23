import ACSP.HurwitzHeckeConjugation
import ACSP.HurwitzHeckeAway
import ACSP.HurwitzHeckeEigen

/-! Local double cosets away from the level give correspondences preserving
both reductions. Their multiplicity is the local index. -/
namespace ACSP.Hurwitz.Hecke
open Words
noncomputable section
variable {S L Y : Type} [Group S] [Group L] [Group Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] {V : OpenSubgroup Y}
set_option maxHeartbeats 2000000

open FiniteModel ACSP.Hurwitz.Arithmetic.ResiduePencil LevelSpace
variable {ρ : S →* Y} (D : LatticeData ρ V L)
    {Q : OpenSubgroup V.toSubgroup} [Q.toSubgroup.Normal] {a : Y}
    {k G : Type} [Field k] [CharP k 2] [Group G] {N : Subgroup H} [N.Normal]
    (R : Reduction N G) (t : k) (root : t^2+t+1 = 0)

theorem difference (away : Away Q a) {b : S} {u : V.toSubgroup}
    (hu : u ∈ Q) (e : ρ b = u.val * a) (l : D.dom b) :
    D.localMap (D.carry b l * l.val⁻¹) ∈ Q := by
  let x := D.localMap l.val
  have hx : x ∈ overlap V (ρ b) := l.property
  rw [e,same_overlap] at hx
  obtain ⟨y,hy,hxy⟩ := away.unchanged x hx
  have eq : D.localMap (D.carry b l) = u * y * u⁻¹ := by
    apply Subtype.ext
    rw [D.agree,show D.rational (D.carry b l) = _ from D.lift_eq b l,map_mul,map_mul,map_inv,e,
      ← D.agree,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,hy]
    dsimp [x]
    group
  rw [map_mul,eq,map_inv]
  have z := Q.toSubgroup.mul_mem (Q.toSubgroup.mul_mem hu hxy)
    (Subgroup.Normal.conj_mem (inferInstance : Q.toSubgroup.Normal) _ (Q.inv_mem hu) x)
  rw [show u * (y*x⁻¹) * (x*u⁻¹*x⁻¹) = u*y*u⁻¹*x⁻¹ by group] at z
  exact z

def TrivialAt (Q : OpenSubgroup V.toSubgroup) : Prop :=
  ∀ l, D.localMap l ∈ Q → D.project l ∈ N ∧
    matrix (t^2) (ACSP.Hurwitz.Arithmetic.squared_root t root) (D.project l) = 1

omit [N.Normal] in
theorem match_local (dense : DenseRange ρ) (away : Away Q a)
    (kill : TrivialAt D (N := N) t root Q) :
    ∃ b : S, (∃ u : V.toSubgroup, u ∈ Q ∧ ρ b = u.val * a) ∧
      (D.domain b).FiniteIndex ∧ (D.domain b).index = (overlap V a).toSubgroup.index ∧
      (∃ s : Reps (D.domain b), ∀ x, s.r x ∈ N) ∧
      ∃ φ : D.domain b →* H, (∀ l, φ (D.proj b l) = D.project (D.carry b l)) ∧
        Compatible R t root (D.domain b) φ := by
  obtain ⟨b,u,hu,e⟩ := rational_rep dense Q a
  have ov : overlap V (ρ b) = overlap V a := by rw [e,same_overlap]
  obtain ⟨φ,hφ⟩ := D.descend b
  refine ⟨b,⟨u,hu,e⟩,D.finite b,by rw [D.degree,ov],
    representatives D away ov (fun l h => (kill l h).1),φ,hφ,?_⟩
  have eq (l : D.dom b) : φ (D.proj b l) =
      D.project (D.carry b l * l.val⁻¹) * (D.proj b l).val := by
    rw [hφ,map_mul,map_inv]
    exact (inv_mul_cancel_right _ _).symm
  constructor
  all_goals
    intro x
    obtain ⟨l,rfl⟩ := D.proj_surj b x
    obtain ⟨hn,hm⟩ := kill _ (difference D away hu e l)
    obtain ⟨hc,hp⟩ := (R.mem _).mp hn
    rw [eq,map_mul]
  · rw [hc,one_mul]
  · rw [hp,one_mul]
  · rw [hm,one_mul]

end
end ACSP.Hurwitz.Hecke

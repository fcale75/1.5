import ACSP.CosetLevels

/-!
# Inserting the split special linear group in the product level

In bases Y the place above t is included by conjugation by Y⁻¹.
The kernel of projection away from t is therefore the principal
special linear group in these bases. A rational representative of
a translation has the same cosets in the similitude group.
-/
namespace ACSP.Picard.Sim
open Matrix Depth Shear Topology Sp
open scoped Matrix
noncomputable section
variable {I A T B R k : Type} [Group A] [TopologicalSpace A] [Group T] [TopologicalSpace T]
    [Group B] [Group R] [Field k] {t q : ℕ} [Fact t.Prime] [Finite I]
    {Γ : Subgroup B}
local notation "G" => GroupAt ℚ_[t] I

def splitCoordinates (Y : I → Mat ℚ_[t]) (g : Split ℚ_[t] I) : G :=
  (1,fun i => SpecialLinearGroup.toGL (changeSL (asUnit (Y i))⁻¹ (g i)))

omit [Finite I] in
theorem split_full (Y : I → Mat ℚ_[t]) (g : Split ℚ_[t] I) :
    splitCoordinates Y g ∈ fullLevel t I q ↔ matrixLevel q Y g := by
  rw [mem_full]
  refine ⟨fun h => h.2,fun h => ⟨⟨0,?_⟩,h⟩⟩
  simp [splitCoordinates]

omit [Finite I] in
theorem split_include (Y : I → Mat ℚ_[t]) (h : J t I q) :
    splitCoordinates Y (splitMap (PadicInt.subring t) t (2*q) Y h) = inclusion t I q h := by
  refine Prod.ext rfl (funext fun i => ?_)
  exact congrArg SpecialLinearGroup.toGL
    (undo_change (asUnit (Y i)) (SpecialLinearGroup.map (PadicInt.subring t).subtype (h i).val))

namespace Square
variable {d : R →* A} {f : R →* B} {δ : Γ →* T} {r : B →* GroupAt ℚ_[t] I}
    (S : Square d f δ r) (w : Split ℚ_[t] I →* A) (Y : I → Mat ℚ_[t])
    (K : OpenSubgroup T) (q : ℕ)

structure SplitAt : Prop where
  local_image : ∀ g, S.j (w g) = (1,splitCoordinates Y g)
  away_kernel : ∀ a, (S.j a).1 = 1 → a ∈ w.range

local notation "ι" => w.comp (splitMap (PadicInt.subring t) t (2*q) Y)

theorem kernel (e : S.SplitAt w Y) :
    (S.away K q).ker.map (S.U K q).toSubgroup.subtype = awayLevel ι := by
  ext x
  rw [away_iff]
  constructor
  · rintro ⟨a,ha,rfl⟩
    have one : (S.j a.val).1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
    obtain ⟨g,hg⟩ := e.away_kernel a.val one
    refine ⟨g,(split_full Y g).mp ?_,hg⟩
    have loc : (S.j a.val).2 ∈ fullLevel t I q := a.property.2
    rwa [← hg,e.local_image] at loc
  rintro ⟨g,hg,rfl⟩
  have h : w g ∈ S.U K q := by
    change (S.j (w g)).1 ∈ K ∧ (S.j (w g)).2 ∈ fullLevel t I q
    rw [e.local_image]
    exact ⟨K.one_mem,(split_full Y g).mpr hg⟩
  refine ⟨⟨_,h⟩,MonoidHom.mem_ker.mpr (Subtype.ext ?_),rfl⟩
  exact congrArg Prod.fst (e.local_image g)

theorem geometry (e : S.SplitAt w Y) (N : OpenNormalSubgroup K.toSubgroup)
    (free : Cosets.Free δ r (shrink K N).toSubgroup)
    (spec : Cosets.SpectralInput δ r (shrink K N).toSubgroup k) :
    Nonempty (BallCohomology k d (Levels.cut (S.cont K q) N) f
      (Levels.cutGroup (Cosets.record δ r K q) N) ι) := by
  rw [Cosets.cut]
  apply Cosets.cohomology _ _ _ free spec
  intro h γ hγ
  have H := (S.mem_cut K q N _).mp hγ
  have ev : S.j (ι h) = (1,inclusion t I q h) := by
    rw [MonoidHom.comp_apply,e.local_image,split_include]
  rw [map_mul,map_inv,ev,S.comm,Prod.fst_mul,Prod.fst_inv,inv_one,one_mul] at H
  exact ⟨⟨f γ,S.incl γ⟩,rfl,H⟩

end Square

end
end ACSP.Picard.Sim


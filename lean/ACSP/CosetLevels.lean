import ACSP.SimilitudeCosets

/-!
# Pullback of a product level on the similitude group

The rational and adelic subgroups embed in a commutative square.
Taking inverse images gives the level of the special unitary group,
and gives the same smaller lattice whether we first shrink away
from t or first restrict to the rational points.
-/
namespace ACSP.Picard.Sim
open Matrix Depth Shear Topology
open scoped Matrix
noncomputable section
variable {I A T B R k : Type} [Group A] [TopologicalSpace A] [Group T] [TopologicalSpace T]
    [Group B] [Group R] [Field k] {t q : ℕ} [Fact t.Prime] [Finite I]
    {Γ : Subgroup B}
local notation "G" => GroupAt ℚ_[t] I

structure Square (d : R →* A) (f : R →* B) (δ : Γ →* T)
    (r : B →* GroupAt ℚ_[t] I) where
  j : A →* T × G
  closed : IsClosedEmbedding j
  incl : ∀ y, f y ∈ Γ
  comm : ∀ y, j (d y) = (δ ⟨f y,incl y⟩,r (f y))

variable {d : R →* A} {f : R →* B} {δ : Γ →* T} {r : B →* GroupAt ℚ_[t] I}

def shrink (K : OpenSubgroup T) (N : OpenNormalSubgroup K.toSubgroup) : OpenSubgroup T :=
  Levels.cut (U := K) (β := MonoidHom.id K.toSubgroup) continuous_id N

theorem shrink_iff (K : OpenSubgroup T) (N : OpenNormalSubgroup K.toSubgroup) (x : T) :
    x ∈ shrink K N ↔ ∃ hx : x ∈ K, (⟨x,hx⟩ : K.toSubgroup) ∈ N :=
  Levels.cut_iff _ _ _

theorem shrink_le (K : OpenSubgroup T) (N : OpenNormalSubgroup K.toSubgroup) : shrink K N ≤ K :=
  fun x hx => ((shrink_iff _ _ x).mp hx).choose

namespace Square
variable (S : Square d f δ r) (K : OpenSubgroup T) (q : ℕ)

def U : OpenSubgroup A where
  toSubgroup := (K.toSubgroup.prod (fullLevel t I q)).comap S.j
  isOpen' := (K.isOpen.prod (full_open q)).preimage S.closed.continuous

theorem compact (cp : IsCompact (K : Set T)) : IsCompact (S.U K q : Set A) :=
  S.closed.isCompact_preimage (cp.prod (isCompact_iff_compactSpace.mpr (full_compact q)))

theorem level (y : R) : f y ∈ Cosets.lattice δ r K.toSubgroup q ↔ d y ∈ S.U K q := by
  rw [Cosets.mem]
  change _ ↔ (S.j (d y)).1 ∈ K ∧ (S.j (d y)).2 ∈ fullLevel t I q
  rw [S.comm]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨S.incl y,h⟩⟩

def away : (S.U K q).toSubgroup →* K.toSubgroup :=
  ((MonoidHom.fst _ _).comp (S.j.comp (S.U K q).toSubgroup.subtype)).codRestrict
    K.toSubgroup (fun x => x.property.1)

theorem cont : Continuous (S.away K q) :=
  (S.closed.continuous.comp continuous_subtype_val).fst.subtype_mk _

end Square

namespace Cosets
variable (δ r) (K : OpenSubgroup T) (q : ℕ)

def record : lattice δ r K.toSubgroup q →* K.toSubgroup :=
  (δ.comp (Subgroup.inclusion (lattice_le δ r K.toSubgroup q))).codRestrict
    K.toSubgroup (fun x => ((mem δ r _ _ _).mp x.property).choose_spec.1)

omit [Finite I] in
theorem cut (N : OpenNormalSubgroup K.toSubgroup) :
    Levels.cutGroup (record δ r K q) N = lattice δ r (shrink K N).toSubgroup q := by
  ext x
  rw [mem]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨h,hK,hr⟩ := (mem _ _ _ _ _).mp y.property
    exact ⟨h,(shrink_iff _ _ _).mpr ⟨hK,hy⟩,hr⟩
  rintro ⟨h,h',hr⟩
  obtain ⟨hk,hN⟩ := (shrink_iff _ _ _).mp h'
  exact ⟨⟨x,(mem _ _ _ _ _).mpr ⟨h,hk,hr⟩⟩,hN,rfl⟩

end Cosets
namespace Square
variable (S : Square d f δ r) (K : OpenSubgroup T) (q : ℕ)

theorem compatible (y : R) (h : f y ∈ Cosets.lattice δ r K.toSubgroup q) :
    Cosets.record δ r K q ⟨_,h⟩ = S.away K q ⟨_,(S.level K q y).mp h⟩ :=
  Subtype.ext (congrArg Prod.fst (S.comm y).symm)

theorem mem_cut (N : OpenNormalSubgroup K.toSubgroup) (x : A) :
    x ∈ Levels.cut (S.cont K q) N ↔
      (S.j x).1 ∈ shrink K N ∧ (S.j x).2 ∈ fullLevel t I q := by
  rw [Levels.cut_iff,shrink_iff]
  exact ⟨fun ⟨hx,hN⟩ => ⟨⟨hx.1,hN⟩,hx.2⟩,fun ⟨⟨hx,hN⟩,h⟩ => ⟨⟨hx,h⟩,hN⟩⟩

end Square

end
end ACSP.Picard.Sim


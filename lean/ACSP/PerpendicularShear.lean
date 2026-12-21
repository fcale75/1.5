import ACSP.PerpendicularOrbit

/-!
# Distinguishing square classes by the first perpendicular coordinate

Use the copy of Sp₄ preserving the last pair, which carries the
definite axis. At a point (t,z,w) the chosen shear acts by the
additive character evaluated at a multiple of c z².
-/
namespace ACSP.Balls
open Matrix Sp Shear Weil
open scoped Matrix
noncomputable section
variable {P k V C I : Type} [Field P] [Field k] [AddCommGroup V] [Module k V]

theorem perpendicular_shear (r : P) : ∃ h : GroupSp (Fin 2) P,
    extendPair 2 P h = upper (Matrix.single 0 0 r) (show (Matrix.single 0 0 r : Mat P).IsSymm from transpose_single _ _ _) := by
  apply (extendPair_range (n := 2) _).mpr
  intro v
  obtain ⟨x,y,rfl⟩ := split v
  rw [upper_act,single_mulVec]
  simp [pairAt,show Fin.last 2 = (2:Fin 3) from rfl]

theorem shear_noncentral {h : GroupSp (Fin 2) P}
    (e : extendPair 2 P h = upper (Matrix.single 0 0 1) (show (Matrix.single 0 0 1 : Mat P).IsSymm from transpose_single _ _ _)) :
    h ∉ Subgroup.center (GroupSp (Fin 2) P) := by
  let B : Mat P := Matrix.single 0 0 1
  have sym : B.IsSymm := transpose_single _ _ _
  have mem : lower B sym ∈ (extendPair 2 P).range := by
    apply (extendPair_range _).mpr
    intro v
    obtain ⟨x,y,rfl⟩ := split v
    rw [lower_act]
    simp [pairAt,B,single_mulVec,show Fin.last 2 = (2:Fin 3) from rfl]
  obtain ⟨g,hg⟩ := mem
  intro cen
  have eq := congrArg (extendPair 2 P) (Subgroup.mem_center_iff.mp cen g)
  rw [map_mul,map_mul,e,hg] at eq
  have t := congrArg Subtype.val eq
  change fromBlocks 1 0 B 1 * fromBlocks 1 B 0 1 =
    fromBlocks 1 B 0 1 * fromBlocks 1 0 B 1 at t
  have proj := congrArg (fun M => M (.inl 0) (.inl 0)) t
  simp [fromBlocks_multiply,B,single_mul_single_same] at proj

variable [TopologicalSpace P] {ψ : P → kˣ} {c : C → P}
    {μ : GroupSp (Fin 3) P →* V ≃ₗ[k] V}
    {M : ∀ l, ThreeVariables ψ (c l)}
    (D : Coordinates I μ (fun l => (M l).ω))

def evaluate : V →ₗ[k] (I × P × P × P) → k where
  toFun y z := (D.p z.1 y).val z.2
  map_add' x y := by funext z; rw [map_add]; rfl
  map_smul' a y := by funext z; rw [map_smul]; rfl

theorem detects : Function.Injective (evaluate D) := by
  intro x y e
  by_contra ne
  obtain ⟨i,nz⟩ := D.detect (x-y) (sub_ne_zero.mpr ne)
  apply nz
  rw [map_sub,sub_eq_zero]
  exact Subtype.ext (funext fun z => congrFun e (i,z))

theorem compact_eval [TopologicalSpace I] (v : V) :
    IsCompact (Function.support (evaluate D v)) := by
  have eq : Function.support (evaluate D v) =
      ⋃ i ∈ Function.support (fun i => D.p i v),
        (fun z => (i,z)) '' Function.support (D.p i v).val := by
    ext ⟨i,z⟩
    constructor
    · intro h
      have ne : D.p i v ≠ 0 := by
        intro zero
        apply h
        change (D.p i v).val z = 0
        rw [zero]
        rfl
      exact Set.mem_iUnion₂.mpr ⟨i,ne,z,h,rfl⟩
    · intro h
      obtain ⟨j,_,w,hw,e⟩ := Set.mem_iUnion₂.mp h
      cases e
      exact hw
  rw [eq]
  exact (D.finite v).isCompact_biUnion
    fun i _ => (D.p i v).property.2.image (continuous_const.prodMk continuous_id)

def frequency (z : I × P × P × P) := c (D.parameter z.1) * z.2.2.1^2

theorem shear_action {r : P} {h : GroupSp (Fin 2) P}
    (e : extendPair 2 P h = upper (Matrix.single 0 0 r) (show (Matrix.single 0 0 r : Mat P).IsSymm from transpose_single _ _ _))
    (v : V) (z : I × P × P × P) :
    evaluate D (μ (extendPair 2 P h) v) z =
      (ψ (r * frequency D z) : k) * evaluate D v z := by
  change (D.p z.1 (μ (extendPair 2 P h) v)).val z.2 = _
  rw [D.equiv,e,(M _).shear,trace_mul_comm,trace_single_mul]
  change (ψ (r * (c (D.parameter z.1) * z.2.2.1 * z.2.2.1)) : k) * _ = _
  rw [mul_assoc (c _),← pow_two]
  rfl

variable [IsTopologicalRing P] [TopologicalSpace I] [DiscreteTopology I]

theorem separate_parameters (d : CharacterData ψ)
    (distinct : ∀ i j, i ≠ j → ∀ a b : P, a ≠ 0 → b ≠ 0 → c i * a^2 ≠ c j * b^2)
    {h : GroupSp (Fin 2) P} (e : extendPair 2 P h =
      upper (Matrix.single 0 0 1) (show (Matrix.single 0 0 1 : Mat P).IsSymm from transpose_single _ _ _))
    (x v : V) :
    ∀ p ∈ Function.support (evaluate D (μ (extendPair 2 P h) v - v)),
    ∀ q ∈ Function.support (evaluate D (μ (extendPair 2 P h) v - v)),
    D.parameter p.1 ≠ D.parameter q.1 →
      ∃ f, Projection.Acts ((orbit (μ.comp (extendPair 2 P)) x).map (evaluate D)) f ∧
        f p ≠ f q := by
  have zero : ψ 0 = 1 := by
    apply mul_left_cancel (a := ψ 0)
    rw [← d.add,add_zero,mul_one]
  have nz (p) (hp : p ∈ Function.support (evaluate D (μ (extendPair 2 P h) v - v))) :
      p.2.2.1 ≠ 0 := by
    intro z
    apply hp
    rw [map_sub,Pi.sub_apply,shear_action D e]
    simp [frequency,z,zero]
  intro p hp q hq ne
  have diff : frequency D p ≠ frequency D q := distinct _ _ ne _ _ (nz p hp) (nz q hq)
  obtain ⟨t,nt⟩ := d.nt
  let r := t / (frequency D p - frequency D q)
  obtain ⟨u,hu⟩ := perpendicular_shear r
  refine ⟨fun z => (ψ (r * frequency D z) : k),⟨?_,?_⟩,?_⟩
  · have cc : Continuous (c ∘ D.parameter) := continuous_of_discreteTopology
    exact (d.lc.comp_continuous (continuous_const.mul ((cc.comp continuous_fst).mul
      (continuous_snd.snd.fst.pow 2)))).comp Units.val
  · rintro _ ⟨y,hy,rfl⟩
    refine ⟨_,Generation.orbit_stable (μ.comp (extendPair 2 P)) x u y hy,?_⟩
    exact funext (shear_action D hu y)
  · intro same
    have eq : ψ (r * frequency D p) = ψ (r * frequency D q) := Units.ext same
    have sum : t + r * frequency D q = r * frequency D p := by
      rw [← eq_sub_iff_add_eq,← mul_sub]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr diff)).symm
    apply nt
    apply mul_right_cancel (b := ψ (r * frequency D q))
    rw [one_mul,← d.add,sum,eq]

end
end ACSP.Balls

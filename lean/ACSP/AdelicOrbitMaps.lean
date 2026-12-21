import ACSP.AdelicOrbitTopology
import ACSP.ComplexHeckeAction

/-! # Right translations on the adelic quotient

Only the quotient description of the spaces is needed. It determines
both maps, even before a comparison of cohomology is chosen. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel Topology Filter
noncomputable section
variable {I Γ R D k : Type} [Group Γ] [Group R] [TopologicalSpace D] [MulAction Γ D]
    [Field k] {t : ℕ} [Fact t.Prime] {q : ℕ} {a : GroupAt ℚ_[t] I}
    (δ : Γ →* R) (τ : Γ →* GroupAt ℚ_[t] I) (U : Subgroup R)
local notation "G" => GroupAt ℚ_[t] I
local notation "P" q => LocalLevel.principal t I q
local notation "J" q:max a:max => LocalLevel.intersection q a
variable [TopologicalSpace R] [IsTopologicalGroup R] [ContinuousConstSMul Γ D]
local notation "Raw" => (R × GroupAt ℚ_[t] I) × D
variable (V : LocalLevel t I)

attribute [local instance] OrbitSpace.top
variable {δ τ U V} {W : LocalLevel t I}

def OrbitSpace.translate (X : OrbitSpace δ τ U D V) (Y : OrbitSpace δ τ U D W)
    (op : IsOpen (U : Set R)) (h : V.allows W a) : C(X.points,Y.points) :=
  (continuousOf (Y.chart op)).comp
    ((project h).comp (continuousOf (X.chart op).symm))

theorem OrbitSpace.translate_point (X : OrbitSpace δ τ U D V) (Y : OrbitSpace δ τ U D W)
    (op : IsOpen (U : Set R)) (h : V.allows W a) (r : R) (g : G) (d : D) :
    X.translate Y op h (X.uniformize ((r,g),d)) = Y.uniformize ((r,g*a),d) := by
  rw [← X.chart_point op,← Y.chart_point op]
  change Y.chart op (project h ((X.chart op).symm (X.chart op (point r g d)))) = _
  rw [Homeomorph.symm_apply_apply,project_point]

omit [IsTopologicalGroup R] [ContinuousConstSMul Γ D] in
theorem OrbitSpace.ext_map (X : OrbitSpace δ τ U D V) {Z : Type} {f g : X.points → Z}
    (h : ∀ r b d, f (X.uniformize ((r,b),d)) = g (X.uniformize ((r,b),d))) : f = g := by
  funext x
  obtain ⟨⟨⟨r,b⟩,d⟩,rfl⟩ := X.quotient.surjective x
  exact h r b d

variable [Fintype I]

def OrbitSpace.diagram (op : IsOpen (U : Set R)) (X : OrbitSpace δ τ U D (P q))
    (L : ∀ a, OrbitSpace δ τ U D (J q a)) : ComplexLevel δ τ U D q where
  base := X.points
  middle a := (L a).points
  left a := (L a).translate X op (LocalLevel.refine (left_leg q a))
  right a := (L a).translate X op (right_leg q a)
  identify := X.chart op
  above a := (L a).chart op
  left_point a r g d := by
    rw [OrbitSpace.chart_point,OrbitSpace.translate_point,mul_one,OrbitSpace.chart_point]
  right_point a r g d := by
    rw [OrbitSpace.chart_point,OrbitSpace.translate_point,OrbitSpace.chart_point]

omit [IsTopologicalGroup R] [Fintype I] in
theorem product_refinement (N : OpenSubgroup (R × G)) :
    ∃ B : OpenSubgroup R, ∀ᶠ j in atTop, B.toSubgroup.prod (fullLevel t I j) ≤ N.toSubgroup := by
  let B := OpenSubgroup.comap (MonoidHom.inl R (G)) (continuous_id.prodMk continuous_const) N
  let C := OpenSubgroup.comap (MonoidHom.inr R (G)) (continuous_const.prodMk continuous_id) N
  refine ⟨B,?_⟩
  filter_upwards [deep_small (C.isOpen.mem_nhds C.one_mem)] with j hj
  rintro ⟨r,g⟩ h
  have x : (r,1) ∈ N := (Subgroup.mem_prod.mp h).1
  have y : (1,g) ∈ N := hj g (mem_full.mp (Subgroup.mem_prod.mp h).2)
  simpa only [Prod.mk_mul_mk,mul_one,one_mul] using N.mul_mem x y

omit [IsTopologicalGroup R] [Fintype I] in
theorem level_compact_open (B : OpenSubgroup R) (cp : IsCompact (B : Set R))
    (V : LocalLevel t I) : IsCompact (B.toSubgroup.prod V.group : Set (R × G)) ∧
      IsOpen (B.toSubgroup.prod V.group : Set (R × G)) :=
  ⟨cp.prod V.property.2,B.isOpen.prod V.property.1⟩

omit [TopologicalSpace R] [IsTopologicalGroup R] in
theorem product_intersection (B : Subgroup R) (q : ℕ) (a : G) :
    B.prod (J q a).group = B.prod (fullLevel t I q) ⊓
      (B.prod (fullLevel t I q)).comap (MulAut.conj (1,a)⁻¹).toMonoidHom := by
  ext ⟨r,g⟩
  rw [Subgroup.mem_prod,mem_intersection,Subgroup.mem_inf,Subgroup.mem_prod,Subgroup.mem_comap]
  change r ∈ B ∧ g ∈ fullLevel t I q ∧ a⁻¹*g*a ∈ fullLevel t I q ↔
    (r ∈ B ∧ g ∈ fullLevel t I q) ∧ (1,a)⁻¹ * (r,g) * (1,a)⁻¹⁻¹ ∈ B.prod (fullLevel t I q)
  rw [inv_inv,Subgroup.mem_prod]
  simp only [Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv,inv_one,one_mul,mul_one]
  tauto

end
end ACSP.Picard.Sim.Ball.DoubleCosets

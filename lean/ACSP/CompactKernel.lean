import ACSP.TraceKernel

/-!
# The compact kernel at an odd split place

One depth works simultaneously for all integral products. The powers
of each element of the kernel with exponents t^n tend to one, so the
orders of finite continuous quotients are invertible modulo two.
-/
namespace ACSP.Sp.Line
open Matrix Filter Topology
open scoped Matrix
noncomputable section
variable {P k : Type} [Field P] [Field k] {O : Subring P} {ψ : P → kˣ} {a b q s : P}

variable [TopologicalSpace P] [IsTopologicalRing P] [CompactSpace O]

theorem small_level (add : ∀ x y, ψ (x+y) = ψ x * ψ y) (lc : IsLocallyConstant ψ)
    (op : (O : Set P) ∈ 𝓝 0) (a b s : P) {v : ℕ → P} (lim : Tendsto v atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Level O ψ a b (v n) s := by
  have zero : ψ 0 = 1 := by
    apply mul_left_cancel (a := ψ 0)
    rw [← add,add_zero,mul_one]
  have near := (lc.isOpen_fiber 1).mem_nhds (show (0:P) ∈ ψ ⁻¹' {1} from zero)
  let f := fun x : P × Binary P => s * (x.1 * trace (dual a b * x.2))
  have cf : Continuous f := continuous_const.mul
    (continuous_fst.mul (continuous_const.matrix_mul continuous_snd).matrix_trace)
  filter_upwards [lim.eventually (eventually_mem_set.mpr op),
    compact_limit f cf (fun _ => by simp [f]) lim (compact_ring O) near] with n hn test
  exact ⟨add,hn,fun X hX Y hY => test (X*Y) ((integralRing O).mul_mem hX hY)⟩

namespace Level
variable (D : Level O ψ a b q s) [T2Space P]

theorem compact (lc : IsLocallyConstant ψ) : CompactSpace D.kernel := by
  have hc : Continuous (fun X : Binary P => s * trace (dual a b * X)) :=
    continuous_const.mul (continuous_const.matrix_mul continuous_id).matrix_trace
  have cp := (compact_ring O).inter_right
    (((lc.comp_continuous hc).comp Units.val).isClosed_fiber 1)
  have ct : Continuous (fun X : Binary P => 1 + q • X) :=
    continuous_const.add (continuous_const_smul q)
  have eq : (D.kernel : Set (SL P)) =
      Subtype.val ⁻¹' ((fun X : Binary P => 1 + q • X) ''
        ((integralRing O : Set _) ∩ {X | (ψ (s * trace (dual a b * X)) : k) = 1})) := by
    ext g
    constructor
    · rintro ⟨X,hX,hg,hψ⟩
      exact ⟨X,⟨hX,hψ⟩,hg.symm⟩
    · rintro ⟨X,⟨hX,hψ⟩,hg⟩
      exact ⟨X,hX,hg.symm,hψ⟩
  apply isCompact_iff_compactSpace.mp
  rw [eq]
  exact SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (cp.image ct)

omit [IsTopologicalRing P] [T2Space P] [CompactSpace O] in
theorem disconnected [TotallyDisconnectedSpace P] : TotallyDisconnectedSpace D.kernel := by
  have : TotallyDisconnectedSpace (Binary P) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → P))
  have : TotallyDisconnectedSpace (SL P) :=
    inferInstanceAs (TotallyDisconnectedSpace {g : Binary P // g.det = 1})
  infer_instance

omit [TopologicalSpace P] [IsTopologicalRing P] [T2Space P] [CompactSpace O] in
theorem powers (t : ℕ) (small : ∃ z ∈ O, q = (t:P)*z) (g : D.kernel) (n : ℕ) :
    ∃ Y ∈ integralRing O, (g.val ^ (t^n)).val = 1 + (t:P)^(n+1) • Y := by
  induction n with
  | zero =>
    obtain ⟨z,hz,hq⟩ := small
    obtain ⟨X,hX,hg,_⟩ := g.property
    exact ⟨z • X,integral_smul hz hX,by rw [pow_zero,pow_one,hg,hq,mul_smul,zero_add,pow_one]⟩
  | succ n ih =>
    obtain ⟨_,⟨B,rfl⟩,e⟩ := ih
    obtain ⟨C,hC⟩ := Depth.deeper t n B
    refine ⟨_,⟨C,rfl⟩,?_⟩
    have cast (r : ℕ) (A : Binary O) :
        O.subtype.mapMatrix (1 + (t:O)^(r+1) • A) =
          1 + (t:P)^(r+1) • O.subtype.mapMatrix A := by
      rw [map_add,map_one]
      congr 1
    rw [pow_succ t,pow_mul,SpecialLinearGroup.coe_pow,e,← cast,← map_pow,hC]
    exact cast (n+1) C

theorem orders (lc : IsLocallyConstant ψ) (t : ℕ) (tk : (t:k) ≠ 0)
    (small : ∃ z ∈ O, q = (t:P)*z) (lim : Tendsto (fun n : ℕ => (t:P)^n) atTop (𝓝 0))
    (N : OpenNormalSubgroup D.kernel) :
    (Nat.card (D.kernel ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0 := by
  have := D.compact lc
  let H := N.toOpenSubgroup.toSubgroup
  have : H.Normal := N.isNormal'
  have : Finite (D.kernel ⧸ H) := H.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  apply Frequency.order_unit
  intro b'
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective H b'
  have contract : Tendsto (fun n : ℕ => g^(t^n)) atTop (𝓝 1) := by
    apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
    apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
    change Tendsto (fun n : ℕ => (g.val ^ (t^n)).val) atTop (𝓝 (1 : Binary P))
    rw [tendsto_nhds]
    intro U op one
    have l : Tendsto (fun n : ℕ => (t:P)^(n+1)) atTop (𝓝 0) := by
      simpa only [pow_succ,zero_mul] using lim.mul_const (t:P)
    have ct : Continuous (fun x : P × Binary P => 1 + x.1 • x.2) :=
      continuous_const.add (continuous_fst.smul continuous_snd)
    filter_upwards [compact_limit _ ct (fun _ => by simp) l (compact_ring O)
      (op.mem_nhds one)] with n hn
    obtain ⟨Y,hY,h⟩ := D.powers t small g n
    change (g.val ^ (t^n)).val ∈ U
    rw [h]
    exact hn Y hY
  obtain ⟨n,hn⟩ := (contract.eventually
    (N.toOpenSubgroup.isOpen.eventually_mem H.one_mem)).exists
  refine ⟨t^n,by rw [Nat.cast_pow]; exact pow_ne_zero _ tk,?_⟩
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr hn

end Level

end
end ACSP.Sp.Line

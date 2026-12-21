import ACSP.ResidualTraceDetection

/-! # Characteristic-zero kernels from global traces and one simple reduction -/
namespace ACSP.Hecke.IntegralModel
open Matrix OddDivision TwoLines
open scoped Matrix
noncomputable section
variable {G k : Type} [Group G] [TopologicalSpace G] [Field k] [IsAlgClosed k]
local notation "K" => PadicAlgCl 2
local notation "O" => order (PadicAlgCl 2)
variable {ρ π : G →* GL (Fin 2) K} (M : Hecke.IntegralModel ρ) (σ : O →+* k)

theorem detects_kernel (irr : (linear (M.modRep σ)).IsIrreducible)
    (x : G) (h : ∀ g, (ρ (x*g)).val.trace = (ρ g).val.trace) : ρ x = 1 := by
  apply MonoidHom.mem_ker.mp
  rw [← M.kernel,MonoidHom.mem_ker]
  apply Units.ext
  have inj : Function.Injective ((O).subtype.mapMatrix : Two (O) → Two K) :=
    fun a b e => Matrix.ext fun i j => Subtype.ext (congrArg (fun X => X i j) e)
  apply inj
  rw [Units.val_one,map_one]
  apply sub_eq_zero.mp
  by_contra nz
  obtain ⟨c,A,eq,i,j,one⟩ := primitive_nonzero _ nz
  have tr (g : G) : (A * (M.τ g).val).trace = 0 := by
    apply (O).subtype_injective
    rw [map_zero,AddMonoidHom.map_trace,← RingHom.mapMatrix_apply,map_mul,eq,
      Matrix.smul_mul,sub_mul,one_mul,← map_mul,← Units.val_mul,← map_mul,
      Matrix.trace_smul,Matrix.trace_sub,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,
      ← AddMonoidHom.map_trace,← AddMonoidHom.map_trace]
    change c • (((M.τ (x*g)).val.trace).val - ((M.τ g).val.trace).val) = 0
    rw [M.trace,M.trace,h,sub_self,smul_zero]
  have red (g : G) : (σ.mapMatrix A * (M.modRep σ g).val).trace = 0 := by
    have eq' := congrArg σ (tr g)
    rw [map_zero,AddMonoidHom.map_trace,← RingHom.mapMatrix_apply,map_mul] at eq'
    exact eq'
  have z := trace_annihilator irr (σ.mapMatrix A) red
  have ne : σ (A i j) = 0 := congrArg (fun X : Two k => X i j) z
  rw [one,map_one] at ne
  exact one_ne_zero ne

theorem same_kernel (N : Hecke.IntegralModel π) (irr : Absolute (M.modRep σ))
    (eq : ∀ g, (ρ g).val.trace = (π g).val.trace) : ρ.ker = π.ker := by
  have simple : (linear (M.modRep σ)).IsIrreducible := by
    have id : (GeneralLinearGroup.map (RingHom.id k)).comp (M.modRep σ) = M.modRep σ := by
      ext g i j
      rfl
    simpa only [id] using irr k (RingHom.id k)
  have other : (linear (N.modRep σ)).IsIrreducible := by
    apply SimpleTrace.simple_of_equal_trace (linear (M.modRep σ))
    intro g
    have a := (M.reduces σ g).1
    rw [eq] at a
    simpa only [linear,MonoidHom.coe_mk,OneHom.coe_mk,Matrix.trace_toLin'_eq] using
      a.unique (N.reduces σ g).1
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  constructor
  · intro hx
    apply N.detects_kernel σ other
    intro g
    rw [← eq,← eq,map_mul,hx,one_mul]
  intro hx
  apply M.detects_kernel σ simple
  intro g
  rw [eq,eq,map_mul,hx,one_mul]

end
end ACSP.Hecke.IntegralModel

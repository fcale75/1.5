import ACSP.InversionCochains
import ACSP.EvaluationClass

/-!
# Evaluation on the Čech complex

Only one open contains the origin. Thus the ideal of the origin
changes the sections in degree zero to the kernel of evaluation
and leaves the cochains unchanged in all higher degrees. The two
first cohomology groups are quotients of the same space of cocycles.
-/
namespace ACSP.Inversion.Cover
noncomputable section
variable {k : Type} [Field k] (D : Cover k)

abbrev Z := (D.d 1).ker

def boundary : D.C 0 →ₗ[k] D.Z :=
  (D.d 0).codRestrict D.Z (fun x => LinearMap.mem_ker.mpr (D.sq 0 x))

def B₀ := D.ev.ker.map D.boundary

abbrev idealH := D.Z ⧸ D.B₀
abbrev H := D.Z ⧸ D.boundary.range

theorem sub : D.B₀ ≤ D.boundary.range := by
  rintro _ ⟨b,_,rfl⟩
  exact D.boundary.mem_range_self b

def forget : D.idealH →ₗ[k] D.H :=
  D.B₀.mapQ D.boundary.range LinearMap.id (fun _ h => D.sub h)

def constant (a : D.C 0) : k →ₗ[k] D.idealH :=
  (D.B₀.mkQ).comp (LinearMap.toSpanSingleton k D.Z (D.boundary a))

theorem constant_inj (a : D.C 0) (one : D.ev a = 1) : Function.Injective (D.constant a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c h
  have mem : c • D.boundary a ∈ D.B₀ := (Submodule.Quotient.mk_eq_zero _).mp h
  obtain ⟨b,hb,e⟩ := mem
  have eq : b = c • a := by
    apply D.noSections
    rw [map_smul]
    exact congrArg Subtype.val e
  change D.ev b = 0 at hb
  rw [eq,map_smul,one,smul_eq_mul,mul_one] at hb
  exact hb

theorem constant_boundary (a : D.C 0) (one : D.ev a = 1) (b : D.C 0) :
    D.constant a (D.ev b) = D.B₀.mkQ (D.boundary b) := by
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨D.ev b • a - b,?_,?_⟩
  · change D.ev (D.ev b • a - b) = 0
    rw [map_sub,map_smul,one,smul_eq_mul,mul_one,sub_self]
  · rw [map_sub,map_smul]
    rfl

def evaluation (a : D.C 0) (one : D.ev a = 1) : Evaluation k D.idealH D.H where
  ι := D.constant a
  π := D.forget
  inj := D.constant_inj a one
  surj := by
    intro y
    obtain ⟨x,rfl⟩ := D.boundary.range.mkQ_surjective y
    exact ⟨D.B₀.mkQ x,rfl⟩
  exact := by
    ext y
    obtain ⟨x,rfl⟩ := D.B₀.mkQ_surjective y
    rw [LinearMap.mem_ker]
    change D.boundary.range.mkQ x = 0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨_,D.constant_boundary a one b⟩
    · rintro ⟨c,h⟩
      have mem := D.sub ((Submodule.Quotient.eq _).mp
        (show D.B₀.mkQ (c • D.boundary a) = D.B₀.mkQ x from h))
      exact (D.boundary.range.sub_mem_iff_right
        (D.boundary.range.smul_mem c (D.boundary.mem_range_self a))).mp mem

def onZ : D.Z →ₗ[k] D.Z :=
  (D.s 1).restrict (by
    intro x hx
    rw [LinearMap.mem_ker,D.comm,LinearMap.mem_ker.mp hx,map_zero])

theorem on_boundary (a : D.C 0) : D.onZ (D.boundary a) = D.boundary (D.s 0 a) :=
  Subtype.ext (D.comm 0 a).symm

def onIdeal : D.idealH →ₗ[k] D.idealH :=
  D.B₀.mapQ D.B₀ D.onZ (by
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨D.s 0 b,LinearMap.mem_ker.mpr ((D.invariant b).trans
      (LinearMap.mem_ker.mp hb)),(D.on_boundary b).symm⟩)

theorem rigid (a : D.C 0) (one : D.ev a = 1) (c : k) :
    D.onIdeal ((D.evaluation a one).ι c) = (D.evaluation a one).ι c := by
  change D.B₀.mkQ (D.onZ (c • D.boundary a)) = D.B₀.mkQ (c • D.boundary a)
  rw [map_smul,on_boundary,map_smul D.B₀.mkQ,map_smul D.B₀.mkQ,← D.constant_boundary a one,
    ← D.constant_boundary a one,D.invariant]

theorem inversion [CharP k 2] (a : D.C 0) (one : D.ev a = 1) (fixed : D.s 0 a = a) :
    ∃ z, (D.evaluation a one).Value D.onIdeal z 1 := by
  obtain ⟨w,dw,e⟩ := D.lift_section a fixed
  let v : D.Z := ⟨w,dw⟩
  refine ⟨D.forget (D.B₀.mkQ v),D.B₀.mkQ v,rfl,?_⟩
  change D.B₀.mkQ (D.onZ v) - D.B₀.mkQ v = D.B₀.mkQ ((1:k) • D.boundary a)
  rw [← map_sub,one_smul,show D.onZ v - v = D.boundary a from Subtype.ext e]

end
end ACSP.Inversion.Cover

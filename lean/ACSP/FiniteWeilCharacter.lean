import ACSP.WildTraceRegular

/-! # Locally constant Weil characters over an algebraic extension of a finite field

The image at degree zero factors through a finite quotient of the local
Galois group. A generator of the degrees contributes one torsion element.
This works without first identifying the character by reciprocity. -/
namespace ACSP.LocalInertia
open FiniteIdeles
open scoped Pointwise
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H : Type} [Group H]
local notation "G" => Galois ℚ_[p]

def weilDegree (p : ℕ) [Fact p.Prime] : weil p →* Multiplicative ℤ :=
  (MonoidHom.snd (Galois ℚ_[p]) (Multiplicative ℤ)).comp (weil p).subtype

theorem finite_degree_zero (r : weil p →* H) (lc : IsLocallyConstant r) :
    (Set.range (r.comp (weilDegree p).ker.subtype)).Finite := by
  obtain ⟨U,op,eq⟩ := isOpen_induced_iff.mp (lc.isOpen_fiber 1)
  have one : (1 : G) ∈ (fun g : G => (g,(1 : Multiplicative ℤ))) ⁻¹' U := by
    change (1 : weil p) ∈ Subtype.val ⁻¹' U
    rw [eq]
    exact map_one r
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (op.preimage (continuous_id.prodMk continuous_const)) one
  let M := N.toOpenSubgroup.toSubgroup
  have : Finite (G ⧸ M) := M.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  let j : (weilDegree p).ker → G ⧸ M := fun x => QuotientGroup.mk x.val.val.1
  have fac : Function.FactorsThrough (r.comp (weilDegree p).ker.subtype) j := by
    intro x y h
    have hx : x.val.val.2 = 1 := x.property
    have hy : y.val.val.2 = 1 := y.property
    have m : x.val.val.1⁻¹ * y.val.val.1 ∈ M := QuotientGroup.eq.mp h
    have mem : x.val⁻¹ * y.val ∈ Subtype.val ⁻¹' U := by
      change (x.val.val.1⁻¹ * y.val.val.1,x.val.val.2⁻¹ * y.val.val.2) ∈ U
      rw [hx,hy,inv_one,one_mul]
      exact sub m
    rw [eq] at mem
    have hit : r (x.val⁻¹ * y.val) = 1 := mem
    rw [map_mul,map_inv,inv_mul_eq_one] at hit
    exact hit
  obtain ⟨f,hf⟩ := (Function.factorsThrough_iff _).mp fac
  rw [hf]
  exact (Set.finite_range f).subset (Set.range_comp_subset_range _ _)

theorem finite_weil_image (r : weil p →* H) (lc : IsLocallyConstant r)
    (torsion : ∀ x : H, IsOfFinOrder x) : (Set.range r).Finite := by
  let d := weilDegree p
  obtain ⟨g,gen⟩ := exists_zpow_surjective d.range
  obtain ⟨a,ha⟩ := g.property
  have fin : (Subgroup.zpowers (r a) : Set H).Finite := (torsion (r a)).finite_zpowers
  apply ((finite_degree_zero r lc).mul fin).subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨n,hn⟩ := gen (d.rangeRestrict x)
  have deg : d a ^ n = d x := by rw [ha]; exact congrArg Subtype.val hn
  have mem : x * (a^n)⁻¹ ∈ d.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow,deg,mul_inv_cancel]
  refine ⟨r (x * (a^n)⁻¹),⟨⟨_,mem⟩,rfl⟩,r a ^ n,Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩,?_⟩
  rw [map_mul,map_inv,map_zpow]
  exact inv_mul_cancel_right _ _

end
end ACSP.LocalInertia

namespace ACSP.Picard.Sim
open LocalInertia IntermediateField
noncomputable section
variable {k I : Type} [Field k] {p : ℕ} [Fact p.Prime]
    (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]
    [Finite I]

include F in
theorem torus_torsion (x : Torus k I) : IsOfFinOrder x := by
  let U := insert x.1.val (Set.range (fun z : I × Fin 3 => (x.2 z.1 z.2).val))
  have : Finite U := ((Set.finite_range _).insert x.1.val).to_subtype
  let L := IntermediateField.adjoin F U
  have : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => Algebra.IsIntegral.isIntegral y)
  have : Finite L := Module.finite_of_finite F
  let u (a : kˣ) (ha : a.val ∈ U) : Lˣ :=
    Units.mk0 ⟨a.val,IntermediateField.subset_adjoin F U ha⟩
      (fun e => a.ne_zero (congrArg Subtype.val e))
  let y : Torus L I := (u x.1 (Set.mem_insert _ _),fun i j =>
    u (x.2 i j) (Set.mem_insert_of_mem _ ⟨(i,j),rfl⟩))
  let f := Units.map L.subtype.toMonoidHom
  let g : Torus L I →* Torus k I := {
    toFun := fun z => (f z.1,fun i j => f (z.2 i j))
    map_one' := Prod.ext (map_one _) (funext fun _ => funext fun _ => map_one _)
    map_mul' := fun _ _ => Prod.ext (map_mul _ _ _) (funext fun _ => funext fun _ => map_mul _ _ _) }
  have eq : g y = x :=
    Prod.ext (Units.ext rfl) (funext fun _ => funext fun _ => Units.ext rfl)
  obtain ⟨n,pos,hn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite y)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,by rw [← eq,← map_pow,hn,map_one]⟩

include F in
theorem finite_weil_torus {r : weil p →* Torus k I} (lc : IsLocallyConstant r) :
    (Set.range (diag.comp r)).Finite := by
  rw [MonoidHom.coe_comp,Set.range_comp]
  exact (finite_weil_image r lc (torus_torsion F)).image _

end
end ACSP.Picard.Sim

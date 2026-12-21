import ACSP.SimilitudeLevels

/-!
# Indices between levels of the similitude group

The full principal groups are compact. Each open subgroup has
index invertible in the coefficient field, including subgroups
obtained by increasing the exponent in the multiplier coordinate.
-/
namespace ACSP.Picard.Sim
open Matrix Shear Depth
open scoped Matrix
noncomputable section
variable {I : Type} {t q m : ℕ} [Fact t.Prime]
local notation "O" => PadicInt.subring t

theorem full_compact (q : ℕ) : CompactSpace (fullLevel t I q) := by
  let _ : CompactSpace O := PadicInt.compactSpace t
  let _ : CompactSpace (P t I (2*q+1)) := compact (invertible t _)
  let a (x : O) := 1 + (t:O)^(2*q+2) * x
  have unit (x : O) : IsUnit (a x) := by
    apply residue_unit
    let r : O →+* ZMod t := PadicInt.toZMod
    change r (1 + (t:O)^(2*q+2) * x) ≠ 0
    rw [map_add,map_mul,map_pow,map_one,map_natCast,ZMod.natCast_self,
      zero_pow (by omega : 2*q+2 ≠ 0),zero_mul,add_zero]
    exact one_ne_zero
  let u (x : O) := Units.map (O).subtype.toMonoidHom (unit x).unit
  have hu (x : O) : (u x).val = (O).subtype (a x) := congrArg (O).subtype (unit x).unit_spec
  have ct : Continuous u := by
    apply Units.isEmbedding_val₀.isInducing.continuous_iff.mpr
    simp only [Function.comp_def,hu]
    have ca : Continuous a := continuous_const.add (continuous_const.mul continuous_id)
    exact continuous_subtype_val.comp ca
  let f := fun z : O × P t I (2*q+1) => (u z.1,z.2.val.2)
  have e : (fullLevel t I q : Set (GroupAt ℚ_[t] I)) = Set.range f := by
    ext g
    rw [SetLike.mem_coe,mem_full]
    constructor
    · intro hg
      obtain ⟨x,hx⟩ := hg.1
      exact ⟨(x,⟨(1,g.2),rfl,hg.2⟩),Prod.ext (Units.ext ((hu x).trans hx.symm)) rfl⟩
    rintro ⟨⟨x,p⟩,rfl⟩
    exact ⟨⟨x,hu x⟩,p.property.2⟩
  apply isCompact_iff_compactSpace.mp
  rw [e]
  exact isCompact_range ((ct.comp continuous_fst).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))

set_option maxHeartbeats 480000 in
def fullDepth (t : ℕ) [Fact t.Prime] (I : Type) (q : ℕ) :
    Level (PadicInt.subring t) (Option I) t (2*q+1) (fullLevel t I q) where
  val j := (blockMap j).comp ((addScalar t I).comp (fullLevel t I q).subtype)
  inj := by
    intro x y eq
    refine Subtype.ext (Prod.ext (Units.ext ?_) (funext fun i => Units.ext (congrFun eq (some i))))
    have h : blockMap none (addScalar t I x.val) = blockMap none (addScalar t I y.val) :=
      congrFun eq none
    rw [scalar_block,scalar_block] at h
    simpa using congrArg (fun A : Mat ℚ_[t] => A 0 0) h
  cont j := (full_cont j).comp continuous_subtype_val
  Y x j := (PadicInt.subring t).subtype.mapMatrix (x.property.2 j).choose
  integral x j := ⟨_,rfl⟩
  formula x j := by
    let X : Mat (PadicInt.subring t) := (x.property.2 j).choose
    change blockMap j (addScalar t I x.val) = g (t:ℚ_[t]) (2*q+1) ((PadicInt.subring t).subtype.mapMatrix X)
    exact (x.property.2 j).choose_spec.trans (mapped_formula (PadicInt.subring t) t (2*q+1) X)

theorem full_disconnected : TotallyDisconnectedSpace (fullLevel t I q) := by
  have : TotallyDisconnectedSpace (Mat ℚ_[t]) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 3 → Fin 3 → ℚ_[t]))
  rw [totallyDisconnectedSpace_iff]
  exact isTotallyDisconnected_of_image (continuous_pi (fullDepth t I q).cont).continuousOn
    (fullDepth t I q).inj (isTotallyDisconnected_of_totallyDisconnectedSpace _)

theorem full_index {k : Type} [Field k] (tk : (t:k) ≠ 0)
    (H : Subgroup (fullLevel t I q)) (op : IsOpen (H : Set (fullLevel t I q))) :
    (H.index : k) ≠ 0 := by
  let _ : CompactSpace O := PadicInt.compactSpace t
  let _ : CompactSpace (fullLevel t I q) := full_compact _
  let _ : TotallyDisconnectedSpace (fullLevel t I q) := full_disconnected
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op H.one_mem
  have h : H.index ∣ N.toOpenSubgroup.toSubgroup.index := Subgroup.index_dvd_of_le hN
  obtain ⟨d,hd⟩ := h
  have nz := (fullDepth t I q).orders tk (padic_lim t) N
  rw [← Subgroup.index_eq_card,hd,Nat.cast_mul] at nz
  exact left_ne_zero_of_mul nz

abbrev relativeLevel (t : ℕ) [Fact t.Prime] (I : Type) (q m : ℕ) :=
  (fullLevel t I m).subgroupOf (fullLevel t I q)

theorem relative_index [Finite I] {k : Type} [Field k] (tk : (t:k) ≠ 0) (q m : ℕ) :
    ((relativeLevel t I q m).index : k) ≠ 0 :=
  full_index tk _ ((full_open m).preimage continuous_subtype_val)

end
end ACSP.Picard.Sim


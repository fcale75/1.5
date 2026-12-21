import ACSP.IsometryFiniteImages
import ACSP.QuadraticKernel

/-! # An odd-order abelianization after inversion rules out rational quadratic characters -/
namespace ACSP.Arithmetic
open Topology Characters Kernel
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {ρ : R →* G}

theorem quadratic_of_odd_ab (dense : DenseRange ρ) (U : OpenSubgroup G)
    (cp : IsCompact (U : Set G)) (odd : Odd (Nat.card (Ab (p ρ U).ker))) :
    QuadraticCongruence ρ := by
  intro f two
  have := torsion_character f (fun x => by rw [show 4 = 2*2 from rfl,pow_mul,two,one_pow])
  let : TopologicalSpace f.range := ⊥
  have : DiscreteTopology f.range := ⟨rfl⟩
  obtain ⟨F,ct,diag⟩ := extend_lattice ρ U cp f.rangeRestrict ⊤ (Set.finite_univ.isCompact)
    (fun _ => Subgroup.mem_top _)
  have kill (a : f.range) : a ^ 2 = 1 := by
    obtain ⟨_,x,rfl⟩ := a
    exact Subtype.ext (two x)
  have le : (p ρ U).ker ≤ F.ker := by
    intro x hx
    let C := (p ρ U).ker
    let z : C := ⟨x,hx⟩
    let g := F.comp C.subtype
    let d := descended g (ct.comp continuous_subtype_val)
    have fin : Finite (Ab (p ρ U).ker) :=
      Nat.finite_of_card_ne_zero (by obtain ⟨k,e⟩ := odd; omega)
    have : Finite (TopologicalAbelianization C) := fin
    have h : F x ^ Nat.card (Ab C) = 1 := by
      change d (Kernel.q C z) ^ Nat.card (TopologicalAbelianization C) = 1
      rw [← map_pow,pow_card_eq_one',map_one]
    obtain ⟨k,eq⟩ := odd
    rw [eq,pow_succ,pow_mul,kill,one_pow,one_mul] at h
    exact MonoidHom.mem_ker.mpr h
  have op : IsOpen (F.ker : Set (GroupOf ρ U)) :=
    (isOpen_discrete ({1} : Set f.range)).preimage ct
  let W : OpenSubgroup G := ⟨F.ker.map (p ρ U),(properties ρ U cp dense).2.1 _ op⟩
  refine ⟨W,fun x hx => ?_⟩
  obtain ⟨a,ha,eq⟩ := hx
  have m : a⁻¹ * j ρ U x ∈ (p ρ U).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,eq]
    exact inv_mul_cancel _
  have h := MonoidHom.mem_ker.mp (le m)
  rw [map_mul,map_inv,MonoidHom.mem_ker.mp ha,inv_one,one_mul,diag] at h
  exact congrArg (fun z : f.range => z.val) h


variable {ι : Type} {L : LocalGroups ι} {δ : R →* L.H} {v : ι}

def OddAbAway (δ : R →* L.H) (v : ι) : Prop :=
  letI := (L.factor v).normal
  let H := (L.factor v).incl.range
  ∃ U : OpenSubgroup L.H, IsCompact (U : Set L.H) ∧
    Odd (Nat.card (Ab (p ((QuotientGroup.mk' H).comp δ) (awayLevel U H)).ker))

theorem OddAbAway.finite (h : OddAbAway δ v) : FiniteAbAway δ v := by
  obtain ⟨U,cp,odd⟩ := h
  exact ⟨U,cp,Nat.finite_of_card_ne_zero (by obtain ⟨k,e⟩ := odd; omega)⟩

theorem OddAbAway.quadratic (h : OddAbAway δ v) (dense : DenseRange δ) :
    QuadraticCongruence δ := by
  have := (L.factor v).normal
  have := factor_closed (L.factor v) (L.inclusion v) (L.projection v)
  obtain ⟨U,cp,odd⟩ := h
  let H := (L.factor v).incl.range
  have := away_disconnected U H cp
  let b := QuotientGroup.mk' H
  have ct : Continuous b := QuotientGroup.continuous_mk
  have cv : IsCompact (awayLevel U H : Set (L.H ⧸ H)) := cp.image ct
  have d : DenseRange (b.comp δ) := (QuotientGroup.mk'_surjective H).denseRange.comp dense ct
  intro f two
  obtain ⟨W,test⟩ := quadratic_of_odd_ab d (awayLevel U H) cv odd f two
  exact ⟨⟨W.toSubgroup.comap b,W.isOpen.preimage ct⟩,fun x hx => test x hx⟩

theorem InvertedAt.odd_ab (h : InvertedAt δ v) : OddAbAway δ v := by
  have := (L.factor v).normal
  have := factor_closed (L.factor v) (L.inclusion v) (L.projection v)
  obtain ⟨U,cp,csp⟩ := h
  refine ⟨U,cp,?_⟩
  let K := (p ((QuotientGroup.mk' (L.factor v).incl.range).comp δ)
    (awayLevel U (L.factor v).incl.range)).ker
  have k : K = ⊥ := csp.trivial cp
  have : Subsingleton K := by rw [k]; infer_instance
  have : Subsingleton (Ab K) := Function.Surjective.subsingleton
    (show Function.Surjective (fun x : K => Additive.ofMul (Kernel.q K x)) from q_surject)
  have e : Nat.card (Ab K) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  exact e.symm ▸ odd_one

end
end ACSP.Arithmetic

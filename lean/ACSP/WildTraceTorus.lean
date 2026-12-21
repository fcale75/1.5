import ACSP.TraceEigenbasis

/-! # The wild trace test at a split auxiliary place

No comparison is needed for the multiplier. The trace on wild inertia
determines a simultaneous eigenbasis in each linear factor. Since the
characters extend to the Weil group, the same basis works on that group.
-/
namespace ACSP.Picard.Sim
open LocalInertia Matrix
open scoped Matrix
noncomputable section
variable {t : ℕ} [Fact t.Prime] {k I : Type} [Field k]
local notation "W" => weil t

def changeBasis (B : I → GL (Fin 3) k) (φ : (W) →* GroupAt k I) :
    (W) →* GroupAt k I :=
  (MulAut.conj ((1,B) : GroupAt k I)⁻¹).toMonoidHom.comp φ

def WildTraces (φ : (W) →* GroupAt k I) (ψ : (W) →* Torus k I) : Prop :=
  ∀ i, ∀ x ∈ weilWild t, ((φ x).2 i).val.trace = ∑ j, ((ψ x).2 i j).val

theorem wild_diagonal (nt : (t:k) ≠ 0) (φ : (W) →* GroupAt k I)
    (ψ : (W) →* Torus k I) (sm : IsLocallyConstant φ) (lc : IsLocallyConstant ψ)
    (tr : WildTraces φ ψ)
    (sep : ∀ i, ∃ w ∈ weilWild t, Function.Injective ((ψ w).2 i)) :
    ∃ B : I → GL (Fin 3) k, ∀ i, ∀ w ∈ weilWild t,
      (changeBasis B φ w).2 i = diagGL ((ψ w).2 i) := by
  let _ : CompactSpace (weilWild t) := weil_compact
  obtain ⟨A⟩ := Wild.exists_average (N := weilWild t) (k := k) (by
    intro U
    obtain ⟨n,h⟩ := weil_powers U
    rw [Subgroup.index_eq_card] at h
    rw [h,Nat.cast_pow]
    exact pow_ne_zero _ nt)
  have each (i : I) : ∃ b : GL (Fin 3) k, ∀ w ∈ weilWild t,
      (φ w).2 i * b = b * diagGL ((ψ w).2 i) := by
    let ρ : weilWild t →* GL (Fin 3) k :=
      { toFun := fun w => (φ w.val).2 i
        map_one' := by simp
        map_mul' := by intros; simp }
    let χ := fun j => (constituent ψ i j).comp (weilWild t).subtype
    have s : IsLocallyConstant ρ :=
      (sm.comp_continuous continuous_subtype_val).comp (fun z => z.2 i)
    have c (j) : IsLocallyConstant (χ j) :=
      (lc.comp_continuous continuous_subtype_val).comp (fun z => z.2 i j)
    obtain ⟨w,hw,h⟩ := sep i
    obtain ⟨b,hb⟩ := A.diagonalize_trace ρ χ s c (fun x => tr i x.val x.property) ⟨w,hw⟩ h
    exact ⟨b,fun x hx => Units.ext (hb ⟨x,hx⟩)⟩
  choose B hB using each
  refine ⟨B,fun i w hw => ?_⟩
  change (((1,B) : GroupAt k I)⁻¹ * φ w * ((1,B) : GroupAt k I)⁻¹⁻¹).2 i = _
  rw [inv_inv]
  change (B i)⁻¹ * (φ w).2 i * B i = _
  rw [mul_assoc,hB i w hw,inv_mul_cancel_left]

theorem wild_torus (nt : (t:k) ≠ 0) (φ : (W) →* GroupAt k I)
    (ψ : (W) →* Torus k I) (sm : IsLocallyConstant φ) (lc : IsLocallyConstant ψ)
    (tr : WildTraces φ ψ)
    (sep : ∀ i, ∃ w ∈ weilWild t, Function.Injective ((ψ w).2 i)) :
    ∃ (B : I → GL (Fin 3) k) (r : (W) →* Torus k I),
      diag.comp r = changeBasis B φ ∧ ∀ w ∈ weilWild t, (r w).2 = (ψ w).2 := by
  let _ : (weilWild t).Normal := weil_normal
  obtain ⟨B,h⟩ := wild_diagonal nt φ ψ sm lc tr sep
  let f := changeBasis B φ
  let p : (W) →* Torus k I := ((MonoidHom.fst _ _).comp f).prod ((MonoidHom.snd _ _).comp ψ)
  have eq (w) (hw : w ∈ weilWild t) : f w = diag (p w) := Prod.ext rfl (funext fun i => h i w hw)
  obtain ⟨r,hr⟩ := toral_of_inertia (weilWild t) f p eq sep
  refine ⟨B,r,MonoidHom.ext hr,fun w hw => ?_⟩
  change (r w).2 = (p w).2
  exact congrArg Prod.snd (diagonal_injective ((hr w).trans (eq w hw)))

end
end ACSP.Picard.Sim

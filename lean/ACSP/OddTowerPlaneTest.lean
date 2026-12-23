import ACSP.OddTowerMinor
import ACSP.OddTowerRestriction
import ACSP.ShearAveraging

/-! # Transferring the rank bound from a separating family of plane restrictions

The map detecting the original vector need not detect any given
twisted quotient. Project first, then choose a map detecting the
projected vector. Only finitely many directions at one scale are used. -/
namespace ACSP.Sp.PlaneTest
open Matrix Shear Frequency Topology Filter
noncomputable section

variable {P k V W : Type*} [Field P] [NeZero (2:P)] [TopologicalSpace P]
    [IsTopologicalRing P] [T2Space P] [Field k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ψ : P → kˣ} (A : CharacterData ψ)
    (t : ℕ) (tk : (t : k) ≠ 0) (lim : Tendsto (fun m : ℕ => (t:P)^m) atTop (𝓝 0))
    (τ : GroupSp (Fin 3) P →* W ≃ₗ[k] W)
    (smooth : ∀ w, IsLocallyConstant (fun g => τ g w))
    (low : ∀ w (M : Mat P), M.IsSymm → freq A.add τ M w → M.rank ≤ 1)

include tk lim smooth low in
omit [T2Space P] in
theorem detects (w : W) (nw : w ≠ 0) :
    ∃ (U : Mat P) (l : W →ₗ[k] k), U.IsSymm ∧ U.rank ≤ 1 ∧ l w ≠ 0 ∧
      ∀ (B : Mat P) (hB : B.IsSymm), l (τ (upper B hB) w) = (ψ (trace (U*B)) : k) * l w := by
  let _ := A.compact
  let μ := τ.comp (N (Fin 3) P).subtype
  have lc (z : W) : IsLocallyConstant (fun g => μ g z) :=
    (smooth z).comp_continuous continuous_subtype_val
  obtain ⟨χ,h⟩ := Frequency.detect μ (fun a b => (commute a b).map μ)
    (periods_of_smooth μ t tk (shrink lim) lc) w nw
  obtain ⟨U,sym,rfl⟩ := all_characters A.add A.O A.lc A.nt A.conductor A.nz A.lim χ
    (smooth_of_occurs μ h (lc w))
  obtain ⟨l,nl,e⟩ := (functional _ _ _).mp h
  exact ⟨U,l,sym,low w U sym h,nl,fun B hB => e (n B hB) w⟩

def Separates (σ : GroupSp (Fin 3) P →* V ≃ₗ[k] V)
    (τ : GroupSp (Fin 3) P →* W ≃ₗ[k] W) : Prop :=
  ∀ y : V, y ≠ 0 → ∃ f : V →ₗ[k] W, f y ≠ 0 ∧ ∀ g z, f (σ g z) = τ g (f z)

include tk lim smooth low in
theorem minor_zero (σ : GroupSp (Fin 3) P →* V ≃ₗ[k] V)
    (sm : ∀ x, IsLocallyConstant (fun g => σ g x)) (sep : Separates σ τ)
    {M : Mat P} {x : V} (sym : M.IsSymm) (occ : freq A.add σ M x) :
    M 0 0 * M 1 1 = M 0 1 * M 1 0 := by
  by_contra ne
  obtain ⟨T,cp,test⟩ := compact_test A sym ne
  let μ := σ.comp (N (Fin 3) P).subtype
  obtain ⟨H,inc,fin⟩ := enclose A.add (MulEquiv.refl (N (Fin 3) P)) μ A.lc M
    t tk lim (fun z => (sm z).comp_continuous continuous_subtype_val) T cp
  obtain ⟨y,ny,hy,_⟩ := Frequency.project μ (traceChar A.add M) H.subtype occ (fin x)
  obtain ⟨f,nf,hf⟩ := sep y ny
  obtain ⟨U,l,su,ru,nl,ev⟩ := detects A t tk lim τ smooth low (f y) nf
  apply test U su ru
  intro B mem hB
  have hb : n B hB ∈ H := by
    rw [← shear_eq A.add]
    exact inc B mem
  have eig : σ (upper B hB) y = (ψ (trace (M*B)) : k) • y := hy ⟨_,hb⟩
  have eq := ev B hB
  rw [← hf,eig,map_smul,map_smul,smul_eq_mul] at eq
  exact Units.ext (mul_right_cancel₀ nl eq)

include tk lim smooth low in
theorem rank_bound {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : GroupSp (Fin 3 ⊕ J) P →* V ≃ₗ[k] V)
    {ι : GroupSp (Fin 3) P →* GroupSp (Fin 3 ⊕ J) P} (act : OnShears ι)
    (sm : ∀ x, IsLocallyConstant (fun g => ρ (ι g) x)) (sep : Separates (ρ.comp ι) τ)
    {M : Matrix (Fin 3 ⊕ J) (Fin 3 ⊕ J) P} {x : V} (sym : M.IsSymm)
    (occ : frequency A.add ρ M x) : M.rank ≤ 1 := by
  by_contra! high
  obtain ⟨U,y,su,ne,h⟩ := two_entries A.add ρ act sym high occ
  exact ne (minor_zero A t tk lim τ smooth low (ρ.comp ι) sm sep su h)

end
end ACSP.Sp.PlaneTest

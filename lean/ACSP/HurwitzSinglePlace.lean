import ACSP.HurwitzSingleShear
import ACSP.FirstPlace

/-! # The auxiliary rank bound for all characters modulo invariants over Q -/
namespace ACSP.Sp.Line.FirstPlace
open Filter Topology OddDivision Detection Kernel Picard
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {G A : Type} [Group G] [TopologicalSpace G] [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] {p : A →* G}
    {ℓ : ℕ} [Fact ℓ.Prime] (a : FirstPlace p ℓ) [Subsingleton a.I]
    [CompactSpace p.ker]

theorem entire (onto : Function.Surjective p) (op : IsOpenMap p) (ex : a.Excludes onto)
    (i : a.I) (x : X A p.ker (Coeff ℓ)) (M : Shear.Mat ℚ_[a.t]) (sym : M.IsSymm)
    (occ : freq a.d.D.add ((adelic (Coeff ℓ) onto (ker_inner p)).comp (a.D i).incl) M x) :
    M.rank ≤ 1 := by
  let ρ := adelic (Coeff ℓ) onto (ker_inner p)
  let _ := a.d.D.compact
  have sm (l : a.I) (y : X A p.ker (Coeff ℓ)) :
      IsLocallyConstant (fun g => ρ (a.factors.j l g) y) :=
    (smooth_adelic onto op (ker_inner p) y).comp_continuous (a.ct l)
  let u := integral_units a.d.D.O a.t (padic_lim a.t)
  apply Shear.single_bound ρ (a.factors.coordinates a.d.D.add u) (padic_nz a.t)
    (padic_lim a.t) (integral_compact a.d.D.O) a.d.D.lc a.d.D.add
    (fun l W _ => a.factors.averaging ρ a.d.D.add u a.d.D.lc a.t a.nonzero
      (padic_lim a.t) sm l W)
    (fun l U _ y => smooth_change (ρ.comp (a.factors.j l)) (sm l) y U)
    ex i x M sym
  exact a.factors.frequency_in_image ρ a.d.D.add u i occ

end
end ACSP.Sp.Line.FirstPlace

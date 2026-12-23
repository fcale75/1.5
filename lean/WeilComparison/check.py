"""Check the Weil, Picard or cohomology comparison from Lean sources under 'lake env' after 'lake build'."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
REVISION = "25d68c071b4859f800ddbe07a3d51f37830104d2"
URL = f"https://raw.githubusercontent.com/openai/math/{REVISION}/lean/"
LOCAL = ("Phase", "Transport", "Covariance", "Realization", "Comparison", "Oscillator",
         "Reduction", "LocalWeil")
TARGETS = ("ACSP.Arithmetic.HamiltonSplit.realized_at_odd_place",
           "ACSP.Arithmetic.HamiltonSplit.reduction_at_odd_place",
           "ACSP.Arithmetic.HamiltonSplit.AllPlacesAt.actual",
           "ACSP.Arithmetic.HamiltonSplit.allClassicalAt.actual")
PICARD_LOCAL = ("SmoothGroup", "PicardClasses", "UniversalComparison", "UniversalFibre",
                "PicardPullback", "PicardLines",
                "StalkSections", "StalkFrames", "StalkProducts", "Transitions",
                "StalkInjective", "StalkSurjective", "StalkPullback", "PicardEquivalence")
PICARD_TARGETS = tuple("ACSP.Inversion.ProjectivePair.Cech.StalkLines." + name for name in
                       ("equivalence", "natural", "poincare_of_representation"))
POINCARE_TARGETS = tuple("ACSP.Inversion.ProjectivePair.Cech." + name for name in
                         ("group_projective", "group_represented", "poincare_proved"))
LIFT_TARGETS = ("ACSP.Arithmetic.TheoremA.classicalIntegralModel.realized",)
COMBINED_TARGETS = ("ACSP.Arithmetic.TheoremA.all_levels_with_poincare",)
DUAL_LOCAL = ("ClassCoordinates", "DualClosed", "DualFibre", "DualPoints",
              "DualDimension", "DualAssembly", "DualInvariance", "GeneratedEval",
              "IteratedBound", "UniformTwist", "BoundedPowers", "DoubleClass",
              "MultipleRow", "DualCriterion", "DualExistence")
DUAL_TARGETS = ("ACSP.PicardDual.hasDual_proved",)
DUAL_A_TARGETS = ("ACSP.Arithmetic.TheoremA.all_levels_with_dual",)
POWER_LOCAL = ("DivisiblePolynomial", "EulerInvariant", "SymmetricChoice",
               "SymmetricLaws", "PowerCovers")
POWER_TARGETS = ("ACSP.Polarization.lawsOnPowers.toInputs",)
TRACE_LOCAL = ("QuotientIndex", "TraceDescent")
TRACE_TARGETS = ("ACSP.Polarization.trace_descent",)
SERRE_LOCAL = ("HighTwist", "TwistMonomials", "TwistResolution", "CoverVanish",
               "ChartTensor", "ChartPowers", "UniformSections", "SerreDiagram",
               "AmpleVanishing")
SERRE_TARGETS = ("ACSP.Polarization.Finiteness.ample_high",
                 "ACSP.Polarization.Euler.serre_vanishing")
SQUARE_LOCAL = ("TensorComparison", "ProductEuler", "SquareMonomial", "SquareChange",
                "EulerGrid", "SquareFormula", "SquareGeometry", "ShiftedMonomials",
                "HighVanishing", "MonomialScale", "SquareHomogeneity", "SymmetricScale",
                "EulerScale", "OneValue", "CharacterBound", "OddComplement",
                "DualBound", "DualDegree", "ImageRR", "ShearEuler", "CrossPull",
                "ShearSquare", "CrossDegree", "PowerIndex")
SQUARE_TARGETS = ("ACSP.Polarization.ProductLaws.toInputs",
                  "ACSP.Polarization.NormalizedPowers.toInputs",
                  "ACSP.Polarization.PowerLaws.toInputs")
POWER_A_TARGETS = ("ACSP.Arithmetic.TheoremA.all_levels_with_product_laws",
                   "ACSP.Arithmetic.TheoremA.all_levels_on_powers",
                   "ACSP.Arithmetic.TheoremA.all_levels_with_index_on_powers",
                   "ACSP.Arithmetic.TheoremA.all_levels_with_one_value")
CUBIC_LOCAL = ("RankFunctions", "FlatLower", "IndexMonomial", "IndexHomogeneous",
               "EulerLower", "EulerComplement", "EulerContinuation", "EulerSelfMap",
               "SquareDegree", "PrincipalReduction", "RankComplement", "MatrixComplement",
               "PowerFan", "SplitCoordinate", "OriginExternal", "OriginInduction",
               "CubicMultiplication", "CubicDilation", "OriginEulerValue",
               "TranslateIndex", "CubicRR", "AmpleIncreasing", "AmpleRoots",
               "AmpleTrace", "NonampleIndex", "EffectiveGenerated", "CurveAdditive",
               "EulerSections", "SectionIndex", "CurveIndex", "HigherIndex",
               "SingleRow", "RowCech", "RowTensor", "RowProduct", "EulerExternal",
               "Copies", "FilteredDescent", "DoubleBasis", "AffineGenerator",
               "DoubleQuotient", "DoubleLine", "DoubleAction", "DoubleFixed",
               "DoubleProjection", "DoubleCopies", "DoubleDescent",
               "SplitIndex", "PowerInduction", "CubicLaws")
CUBIC_TARGETS = ("ACSP.Polarization.HigherIndexOnPowers.nonample",
                 "ACSP.Polarization.NonampleIndexOnPowers.pair",
                 "ACSP.Polarization.PairIndexOnPowers.products",
                 "ACSP.Inversion.ProjectivePair.Cech.ample_cubic_of_curve")
CUBIC_A_TARGETS = ("ACSP.Arithmetic.TheoremA.all_levels_from_unsplit_index",
                   "ACSP.Arithmetic.TheoremA.all_levels_from_higher_index",
                   "ACSP.Arithmetic.TheoremA.all_levels_from_nonample_index",
                   "ACSP.Arithmetic.TheoremA.all_levels_from_index",
                   "ACSP.Arithmetic.TheoremA.all_levels_from_symmetric_index")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def stage(directory, checkout, here=HERE, modules=LOCAL, manifest="sources.txt"):
    """Copy only the listed source files. The order is an import order."""
    sources = []
    for row in (here / manifest).read_text().splitlines():
        digest, name = row.split()
        if not re.fullmatch(r"OAI/[\w/]+\.lean", name):
            raise ValueError(name)
        if checkout is not None:
            data = (checkout / name).read_bytes()
        else:
            with urlopen(URL + name, timeout=60) as response:
                data = response.read()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError("Unexpected source version for " + name)
        dest = directory / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        sources.append(name)
    return sources + stage_local(directory, here, modules)


def stage_local(directory, here, modules):
    sources = []
    for module in modules:
        name = module + ".lean"
        (directory / name).write_bytes((here / name).read_bytes())
        sources.append(name)
    return sources


def audit(output, targets=TARGETS):
    for name in targets:
        match = re.search(re.escape("'" + name + "' depends on axioms:") +
                          r"\s*\[([^\]]+)\]", output)
        if not match or {a.strip() for a in match[1].split(",")} != STANDARD:
            raise SystemExit("Missing or unexpected axiom report for " + name)


def compile_sources(directory, sources, targets=TARGETS):
    env = os.environ.copy()
    paths = [str(directory)] + [os.path.abspath(p) for p in
                                env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join(paths)
    for index, name in enumerate(sources, 1):
        print(f"{index}/{len(sources)}  {name}", flush=True)
        options = [] if name.startswith("OAI/") else ["-E", "warning"]
        result = subprocess.run(["lean", "-DautoImplicit=false", *options, "-o",
                                 name[:-5] + ".olean", name],
                                cwd=directory, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.stdout:
            print(result.stdout, flush=True)
        result.check_returncode()
        if name == "UniversalFibre.lean":
            audit(result.stdout, ("ACSP.Inversion.ProjectivePair.Cech.PicardFunctor.universalAt.identify",))
        if name == "ShearSquare.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.cross_square",))
        if name == "CrossDegree.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.rr_from_cross",))
        if name == "DualDegree.lean":
            audit(result.stdout, ("ACSP.Polarization.dual_degree",))
        if name == "ImageRR.lean":
            audit(result.stdout, ("ACSP.Polarization.rr_on_image",))
        if name == "EulerSelfMap.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.scale_self",))
        if name == "PrincipalReduction.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.rr_from_principal",))
        if name == "MatrixComplement.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.power_complements",))
        if name == "OriginInduction.lean":
            audit(result.stdout, ("ACSP.Polarization.origin_product",))
        if name == "CubicDilation.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.cubic_degrees",))
        if name == "OriginEulerValue.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.origin_value",))
        if name == "AmpleIncreasing.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.ample_increasing",))
        if name == "AmpleRoots.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.ample_roots",))
        if name == "AmpleTrace.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.ample_trace",))
        if name == "NonampleIndex.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.NonampleIndex.pair",))
        if name == "EffectiveGenerated.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.effective_generated",))
        if name == "CurveAdditive.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.curve_additive",))
        if name == "EulerSections.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.generated_positive",))
        if name == "SectionIndex.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.index_zero",))
        if name == "CurveIndex.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.curve_index",))
        if name == "HigherIndex.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.of_higher_index",))
        if name == "SingleRow.lean":
            audit(result.stdout, ("ACSP.Polarization.SingleRow.above",))
        if name == "RowCech.lean":
            audit(result.stdout, ("ACSP.Polarization.SingleRow.cech_above",))
        if name == "RowTensor.lean":
            audit(result.stdout, ("ACSP.Polarization.SingleRow.tensor_cover",))
        if name == "RowProduct.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.concentrated_external",))
        if name == "EulerExternal.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.external_polynomial",))
        if name == "Copies.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.Copies.descend",))
        if name == "FilteredDescent.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.filtered_descent",))
        if name == "DoubleBasis.lean":
            audit(result.stdout, ("ACSP.Polarization.DoubleCover.restrict",))
        if name == "AffineGenerator.lean":
            audit(result.stdout, ("ACSP.Polarization.DoubleCover.affine_frame",))
        if name == "DoubleQuotient.lean":
            audit(result.stdout, ("ACSP.Polarization.DoubleCover.quotient_frame",))
        if name == "DoubleLine.lean":
            audit(result.stdout, ("ACSP.Polarization.DoubleCover.line",))
        if name == "DoubleAction.lean":
            audit(result.stdout, ("ACSP.Polarization.DoubleCover.quotient_pull",))
        if name == "DoubleFixed.lean":
            audit(result.stdout, ("ACSP.Polarization.DoubleCover.trivial_quotient",))
        if name == "DoubleProjection.lean":
            audit(result.stdout, ("ACSP.Polarization.DoubleCover.project_apply",))
        if name == "DoubleCopies.lean":
            audit(result.stdout, ("ACSP.Polarization.DoubleCover.copies",))
        if name == "DoubleDescent.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.IsogenyTower.descend",
                                  "ACSP.Polarization.Snapper.tower_power",))
        if name == "SplitIndex.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.SplitPair.index",))
        if name == "PowerInduction.lean":
            audit(result.stdout, ("ACSP.Polarization.UnsplitIndexOnPowers.pair",))
        if name == "TranslateIndex.lean":
            audit(result.stdout, ("ACSP.Polarization.Snapper.translated_index",))
        if name == "CubicRR.lean":
            audit(result.stdout, ("ACSP.Polarization.rr_of_origin",))
        if name == sources[-1]:
            audit(result.stdout, targets)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, help="Path to openai/math/lean for offline use")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--cohomology", action="store_true", help="Compare line bundles, cohomology and Euler characteristics")
    mode.add_argument("--picard", action="store_true", help="Check the Picard comparison instead")
    mode.add_argument("--poincare", action="store_true", help="Prove the full universal property")
    mode.add_argument("--theorem-a", type=Path, metavar="FLT", help="Combine all three proofs using the pinned FLT checkout")
    parser.add_argument("--dual", action="store_true", help="Prove I.3 and reduce I.1 on each quotient to a single value")
    args = parser.parse_args()
    if args.dual and args.cohomology:
        parser.error("Check --cohomology separately from --dual")
    if args.dual and args.picard:
        parser.error("--dual needs the universal family, omit --picard")
    here, modules, targets = HERE, LOCAL, TARGETS
    if args.picard or args.poincare or args.theorem_a or args.dual:
        here, modules, targets = HERE.parent / "PicardComparison", PICARD_LOCAL, PICARD_TARGETS
    comparison = ("CoefficientComparison",)
    coh_targets = tuple("ACSP.Polarization.Snapper." + name for name in
                        ("trivial_iff_frame", "vanishing_coefficient", "euler_coefficient"))
    manifest = "sources.txt"
    if args.cohomology:
        manifest = "cohomology.txt"
        here, modules, targets = HERE.parent / "PicardComparison", comparison, coh_targets
    root = HERE.parent / ".lake"
    root.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=root) as work:
        directory = Path(work)
        compile_sources(directory, stage(directory, args.checkout, here, modules, manifest), targets)
        if args.poincare or args.theorem_a or args.dual:
            proof = stage(directory, args.checkout, here, ("GroupProjective", "Poincare"), "representability.txt")
            compile_sources(directory, proof, POINCARE_TARGETS)
        if args.dual:
            dual = stage(directory, args.checkout, here, DUAL_LOCAL, "dual.txt")
            compile_sources(directory, dual, DUAL_TARGETS)
            powers = stage_local(directory, here, POWER_LOCAL)
            compile_sources(directory, powers, POWER_TARGETS)
            coh = stage(directory, args.checkout, here, comparison, "cohomology.txt")
            compile_sources(directory, coh, coh_targets)
            descent = stage(directory, args.checkout, here, TRACE_LOCAL, "trace.txt")
            compile_sources(directory, descent, TRACE_TARGETS)
            square = stage(directory, args.checkout, here, SQUARE_LOCAL, "square.txt")
            # HighVanishing supplies the statement shared by both approaches.
            split = square.index("HighVanishing.lean") + 1
            compile_sources(directory, square[:split], ("ACSP.Polarization.Euler.image_vanishing",))
            serre = stage_local(directory, here, SERRE_LOCAL)
            compile_sources(directory, serre, SERRE_TARGETS)
            compile_sources(directory, square[split:], SQUARE_TARGETS)
            cubic = stage_local(directory, here, CUBIC_LOCAL)
            compile_sources(directory, cubic, CUBIC_TARGETS)
        if args.theorem_a:
            curve = runpy.run_path(str(HERE.parent / "Weierstrass" / "check.py"))
            curve["check"](directory, curve["prepare"](args.theorem_a, directory))
            compile_sources(directory, stage(directory, args.checkout))
        if args.theorem_a or not (args.cohomology or args.picard or args.poincare or args.dual):
            lifts = stage_local(directory, HERE, ("TheoremALifts",))
            compile_sources(directory, lifts, LIFT_TARGETS)
        if args.theorem_a:
            final = stage_local(directory, here, ("AllLevels",))
            compile_sources(directory, final, COMBINED_TARGETS)
            if args.dual:
                variant = stage_local(directory, here, ("TheoremADual",))
                compile_sources(directory, variant, DUAL_A_TARGETS)
                restricted = stage_local(directory, here, ("PowerTheoremA",))
                compile_sources(directory, restricted, POWER_A_TARGETS)
                model = stage_local(directory, here, ("CubicRRModel",))
                compile_sources(directory, model, ("ACSP.Polarization.cubic_riemann_roch",))
                normalized = stage_local(directory, here, ("CubicTheoremA",))
                compile_sources(directory, normalized, CUBIC_A_TARGETS)

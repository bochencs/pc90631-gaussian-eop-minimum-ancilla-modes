# PC-90631: Resolution of the Minimum-Ancilla-Mode Conjecture for Gaussian Entanglement of Purification

## Problem Addressed
Let $\rho_{AB}$ be a finite-energy bosonic Gaussian state on $N_A + N_B$ modes ($N_A, N_B \in \mathbb{N} = \{0, 1, 2, \dots\}$). For nonnegative integers $a, b \in \mathbb{N}$, define
$$
F_{a,b}(\rho_{AB}) := \inf\bigl\{ S(\psi_{AA'}) : \psi_{AA'BB'}\ \text{pure Gaussian},\ \mathrm{Tr}_{A'B'}\psi = \rho_{AB},\ N_{A'}=a,\ N_{B'}=b \bigr\},
$$
with $\inf \emptyset := +\infty$. Physics Commons **PC-90631** (Conjecture 2 of Windt, Jahn, Eisert, and Hackl, *SciPost Phys.* **10**, 066 (2021), `arXiv:2009.11884`) asks whether
$$
\inf_{a,b \ge 0} F_{a,b}(\rho_{AB}) = F_{N_A, N_B}(\rho_{AB})
$$
for every such marginal, with the right-hand infimum attained by a finite pure Gaussian covariance matrix.

## Result
**Proved in full generality (affirmative for all $N_A, N_B \ge 0$).**

- **Theorem A (Main Theorem):** Let $r = r_{\mathrm{mix}}(\rho_{AB}) \in \{0, \dots, N_A + N_B\}$ be the number of symplectic eigenvalues of $\rho_{AB}$ strictly greater than $1$.
  1. The feasible set for $F_{a,b}(\rho_{AB})$ is nonempty if and only if $a + b \ge r$. For every pair $(a,b)$ with $a + b \ge r$, $F_{a,b}(\rho_{AB})$ is finite and attained by a pure Gaussian purification with a finite covariance matrix.
  2. For every finite-energy bosonic Gaussian state $\rho_{AB}$ on $N_A + N_B$ modes, $\inf_{a,b \ge 0} F_{a,b}(\rho_{AB}) = F_{N_A, N_B}(\rho_{AB})$, attained by a finite pure Gaussian covariance matrix.
- **Corollary 1:** $F_{N_A, N_B}(\rho_{AB}) \le \min(S(\rho_A), S(\rho_B))$, and every minimizer of $F_{a,b}(\rho_{AB})$ has at most $k \le N_A + N_B$ entangled Schmidt pairs across $AA'|BB'$.

### Proof Structure
1. **Theorem 1 (Coercivity and Finite-Covariance Attainment):** A Schur-complement lower bound proves $S(V_{AA'}) \ge \frac{1}{N_A+a}\ln(\det(V_{A/E})^{1/2}\mu_1) - \ln 2$, bounding the Williamson-normalized ancilla block along any minimizing sequence and yielding finite-covariance attainment by compactness and symplectic Gram–Schmidt.
2. **Lemma 3 and Theorem 2 (Stationary Mode-Decoupling Theorem):** An explicit involutive symplectic transformation eliminates the first-order mixed-pure block perturbation, giving exact first-order differentiability along horizontal symplectic variations even with unit (pure) and degenerate symplectic eigenvalues. First-order stationarity implies $d_L + d_R \le 2k$. Constructing the $\Omega$-invariant hulls $H_A = U_A + \Omega_{p_L} U_A$ and $H_B = U_B + \Omega_{p_R} U_B$ produces orthogonal symplectic subspaces $Z_A \subseteq \widetilde{W}_{A'} \cap L_{\mathrm{pure}}$ and $Z_B \subseteq \widetilde{W}_{B'} \cap R_{\mathrm{pure}}$ of even dimensions $2q_A, 2q_B$ that decouple as uncorrelated vacuum modes and satisfy $(a - q_A) + (b - q_B) \le N_A + N_B$.
3. **Theorem 3 (Gaussian Ancilla Reduction Lemma):** For any Gaussian state $\rho_{AA'}$ with $a > N_A$, a pure Gaussian minorant $\gamma \le V_{AA'}$ decouples $a - N_A$ vacuum modes locally on $A'$. Regularization, Bochner displacement representation, discrete approximation, and Lindblad's joint convexity and lower semicontinuity of quantum relative entropy yield $S(\rho_{A\tilde{A}'_1}) \le S(\rho_{AA'})$, redistributing any unbalanced allocation with $a_2 + b_2 = N_A + N_B$ to $(N_A, N_B)$ without increasing entropy.

### Scope and Conventions
- Applies to all finite-energy bosonic Gaussian states $\rho_{AB}$ on $N_A + N_B$ modes ($N_A, N_B \ge 0$), including $N_A = 0$, $N_B = 0$, pure/partially pure marginals, and degenerate symplectic spectra.
- Stays strictly inside the Gaussian purification family (does not assume or address Conjecture 1 on non-Gaussian purifications).
- Uses natural logarithms $\ln$ (any base $>1$ scales $S$ by a positive constant without altering any result) and convention $V_{\alpha\beta} = \mathrm{Tr}(\rho\{\hat{r}_\alpha - d_\alpha, \hat{r}_\beta - d_\beta\})$, $V_{\mathrm{vac}} = I_{2N}$.

## Directory Contents
- `PC90631.tex`, `PC90631.pdf`: Complete self-contained mathematical proof (15 pages, compiled cleanly with zero warnings and zero unresolved references).
- `PC90631.lean`: Machine-checked Lean 4.35.0 formalization (837 lines, 10 top-level theorems covering Lemmas 1(a), 2(a)–(b), 3, Theorem 2, and mode-count reduction arithmetic; zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- `lean_verification.log`: Captured output of Lean 4.35.0 clean build, `#print axioms` audit, and `lake env leanchecker --verbose PC90631` (exit code 0).
- `check.py`: Deterministic standalone Python 3 verification script using only the standard library (`fractions.Fraction` exact rational linear algebra and 60-digit `decimal.Decimal` arithmetic).
- `checks.txt`: Captured deterministic stdout of `python3 -B check.py`.
- `SHA256SUMS`: SHA-256 checksums for all files in this directory.

## Offline Reproduction Commands
Verify checksums and run the exact verification suite (requires only Python 3 standard library):
```sh
shasum -a 256 -c SHA256SUMS
python3 -B check.py | diff -u checks.txt -
```

Recompile the PDF (two passes):
```sh
pdflatex -interaction=nonstopmode -halt-on-error PC90631.tex
pdflatex -interaction=nonstopmode -halt-on-error PC90631.tex
```

Verify the Lean 4.35.0 formalization in a Lean 4.35.0 + Mathlib project containing `PC90631.lean`:
```sh
lake build PC90631
lake env leanchecker --verbose PC90631
```

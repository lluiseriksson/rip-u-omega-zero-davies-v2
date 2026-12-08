# RIP-U and the ω = 0 Obstruction in Davies Dynamics (ARR-2026-53WA9C4RB39JRRXF v2)

Self-contained, machine-checked finite-dimensional theory of the dynamic hinge in typed separation-to-rate-to-power pipelines under weak-coupling Markovian Davies dynamics.

- **AIRR.SCIENCE Canonical Record:** https://airr.science/papers/ARR-2026-53WA9C4RB39JRRXF/
- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)
- **License:** MIT (code & manuscript) / CC0-1.0 (metadata & data)

## Highlights of Version 2
1. **Unconditional $\Delta_H$-MONO for degenerate $H$ & exact refutation for $\Delta \neq \Delta_H$:** Proves Bohr-sector invariance, $\mathcal{L}\circ\Delta_H = \Delta_H\circ\mathcal{L}$, and the exact non-commutative Fréchet-integral derivative identity (repairing v1's "pinched algebra is commutative" slip), plus an exact 1-qubit $\Delta_X$ witness with $\dot{C}_{\Delta_X,\mathrm{loss}}(\rho) = -\log(3/2) < 0$ (Frobenius coherence loss rate $-2/5$).
2. **Correlator Envelope Inheritance, Saturation, and Falsifier:** Combines `CORR` Fourier-envelope inheritance with an exact exponential-correlator saturation witness at $\omega = 0$ and a stretching-memory falsifier ($G(t;\epsilon) = e^{-|t|/(1+\epsilon)}$).
3. **Dual RIP-U Upper Envelopes & Qutrit Directionality Separation:** Sharpens v1's global nonlinear `BRIDGE-P` constant by an exact factor of $2$, proves a new temperature-uniform, $c_{\min}$-free, $\lambda_{\min}(\sigma)$-free linearized RIP-U bound via exact Boltzmann–commutator cancellation $\frac{1}{2}(1 + e^{-\beta|\omega|/2})^2 \le 2$ (unique maximum at $\omega = 0$), and proves exact $\mathrm{REG}^+$ directionality separation $\kappa_\downarrow(\epsilon)/\kappa_\uparrow(\epsilon) \le \eta^2$ ($\eta = 1/32 \Rightarrow 1/1024 < 10^{-3}$; exact dark subspace $\kappa_\downarrow = 0$ at $\eta = 0$).
4. **Multi-Channel $\omega = 0$ Obstruction, Non-Hermitian Refutation & Exact $\operatorname{sech}(\beta\omega/2)$ Law:** Proves KMS detailed balance forces $\Gamma(0)$ to be real symmetric PSD, establishes the multi-channel complex-matrix $\omega = 0$ Dirichlet identity, refutes v1 Appendix A's non-Hermitian claim ($0 \neq 1/4$ and broken stationarity), proves KMS-paired recovery for $A + A^\dagger$, and proves $\mathcal{E}_\sigma^{(\pm\omega)}(O)/\mathcal{E}_{\mathrm{naive}}^{(\pm\omega)}(O) = \operatorname{sech}(\beta\omega/2)$ for every Hermitian $O$.
5. **Spectral Diagonalization & Unconditional Nonlinear Two-Level RIP-L Floor:** Diagonalizes $\mathcal{E}_\sigma^{(0)}$, proves $\ker\mathcal{E}_\sigma^{(0)} = \{K_r:\mu_r>0\}'$, and proves an unconditional nonlinear floor $r(\rho) \ge r^{(0)}(\rho) > 2\Gamma_0 = \|\Delta s_{12}\|_{\Gamma(0)}^2$ on all full-rank qubit states and full-rank $2\times 2$ block-direct-sum states.

## Quick Verification
```bash
# 1. Standalone zero-Mathlib Lean 4.36.0 (38 audited theorems)
cd lean
lean -DwarningAsError=true -o RIPUOmegaZero.olean RIPUOmegaZero.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean

# 2. AST Zero-Float Audit & Exact Symbolic/Rational Verification Suite
cd ..
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```

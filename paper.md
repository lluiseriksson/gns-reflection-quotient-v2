# The Quotient That Is Not the Identity: Arbitrary-Depth Degenerate Reflection Pairings, Transfer-Operator Null-Space Invariance, and Exact Isometric GNS Reconstruction

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden; `editor@airr.science`)  
**Identifier:** `ARR-2026-2TBRDN2DE598KSXD` (`v2`)  
**Canonical URL:** https://airr.science/papers/ARR-2026-2TBRDN2DE598KSXD/  
**Public Code Repository:** https://github.com/lluiseriksson/gns-reflection-quotient-v2 (`v1.0.2`)

## Summary

Version 2 upgrades `ARR-2026-2TBRDN2DE598KSXD` from a 6-page fixed $(q=2, m=2)$ note into a completely self-contained arbitrary-depth ($m \ge 1$), arbitrary-alphabet ($q \ge 2$), general-kernel GNS / Osterwalder–Schrader quotient theory, machine-checked in standalone zero-Mathlib Lean 4.36.0 (44 audited theorems across `GNSQuotientCore.lean` and `GNSQuotientModels.lean`) and cross-checked by an AST-audited zero-floating-point exact Python/SymPy suite (6 suites, 7/7 `pytest -W error`).

Key results:
1. **Abstract Hermitian GNS theory over $\mathbb{Q}[i]$ and $\mathbb{C}$:** square-root-free Cauchy–Schwarz, exact radical–isotropic cone equivalence $\mathcal{I} = \mathcal{R}$, abstract OS semigroup null-space invariance $\tau(\mathcal{R}) \subseteq \mathcal{R}$ for symmetric shifts, and a direct Lean `Quot` inner-product type with certified strict positive definiteness and self-adjoint operator lifting.
2. **Normalized arbitrary-depth factorization and sharp three-regime phase classification:** exact open-boundary partition function $Z_{2m} = q(a+(q-1)b)^{2m-1}$, orthogonal mean/fluctuation decomposition, ferromagnetic $\mathcal{N}_m = \ker\Phi_m$ ($\dim \mathcal{N}_m = q^m - q$), critical $\beta = 0$ rank-$1$ collapse ($\dim \mathcal{N}_m = q^m - 1$), and antiferromagnetic breakdown ($2(a-b) < 0$).
3. **Constructive splitting and complete null basis:** explicit right inverse $R_m$, idempotent conditional-expectation projection $P_m = R_m \circ \Phi_m$, and $q(q^{m-1}-1)$ unconditionally orthogonal, linearly independent spanning basis vectors $N_{c,y}$ of $\ker\Phi_m$.
4. **Inductive-limit algebra $\mathcal{A}_+$, temporal shift, and exact isometric reconstruction:** depth-inclusion invariance, shift–transfer intertwining $\Phi_{m+1}(\tau A) = K\Phi_m(A)$, null-space invariance, exact orthogonal and Helmert/Pythagorean unitary isometries, and transfer contraction with exact ratio $r_q = (a-b)/(a+(q-1)b)$.
5. **Perron-consistency dichotomy ($h \neq 0$):** open-boundary depth-inclusion failure on $K_{\mathrm{field}} = [[5,2],[2,2]]$ (defect $30 \neq 0$) and universal restoration by Perron-weighted boundary measures $\mu_{2m}^{(\psi)}$ ($\psi = (2,1), \lambda_{\mathrm{PF}} = 6$).
6. **1+1D axial-gauge bijection and periodic-ring contrast.**

Companion AIRR.SCIENCE papers:
- https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/
- https://airr.science/papers/ARR-2026-223XBWQ8PQ8Z2RDS/
- https://airr.science/papers/ARR-2026-3NE8S0F70089P8PF/

import numpy as np
import matplotlib.pyplot as plt
from scipy.special import lambertw

C_H = 20.0      # uF/cm^2 (typical EDL ceiling)
C_ref = 1.0     # uF/cm^2
V0 = 1.5        # V (half-cell reference window)
C_Q = np.logspace(-1, 4.5, 1000)

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.6), dpi=200)

# Panel A: Shockley-Queisser Envelope
betas = [
    (0.052, r"Outer-sphere ($\beta = 52$ mV)", "#1f77b4"),
    (0.120, r"Moderately catalytic ($\beta = 120$ mV)", "#ff7f0e"),
    (0.250, r"Strongly catalytic ($\beta = 250$ mV)", "#d62728"),
]
for beta, label, col in betas:
    C_tot = (C_Q * C_H) / (C_Q + C_H)
    V_safe = np.maximum(0.0, V0 - beta * np.log(C_Q / C_ref))
    E = 0.5 * C_tot * V_safe**2
    ax1.semilogx(C_Q, E, lw=2.2, color=col, label=label)

    Lam = (V0 - beta * np.log(C_H / C_ref)) / beta - 2.0
    x_star = 0.5 * np.real(lambertw(2.0 * np.exp(Lam)))
    CQ_star = C_H * x_star
    E_star = 2.0 * C_H * beta**2 * x_star * (1.0 + x_star)
    ax1.scatter([CQ_star], [E_star], color=col, s=55, zorder=5, edgecolor="k")
    ax1.annotate(f"$C_Q^*={CQ_star:.0f}$", (CQ_star, E_star),
                 textcoords="offset points", xytext=(6, 5), fontsize=8.5, color=col)

ax1.axhline(0.5 * C_H * V0**2, ls="--", color="gray", lw=1.2, label="Ideal Helmholtz ceiling")
ax1.set_xlabel(r"Quantum Capacitance $C_Q$ ($\mu\mathrm{F\,cm^{-2}}$)")
ax1.set_ylabel(r"Areal Energy Density $E$ ($\mu\mathrm{J\,cm^{-2}}$)")
ax1.set_title("(a) Supercapacitor Shockley–Queisser Bound")
ax1.set_ylim(0, 25)
ax1.legend(frameon=False, fontsize=8.5)
ax1.grid(alpha=0.25)

# Panel B: Bathtub DOS Placement Envelope
f = np.linspace(0.01, 1.0, 400)
ax2.fill_between(f, f**2, 2*f - f**2, color="#1f77b4", alpha=0.18, label="Accessible DOS-shaping region")
ax2.plot(f, 2*f - f**2, lw=2.3, color="#2ca02c", label=r"Upper bound (DOS at voltage edge): $2f - f^2$")
ax2.plot(f, f, lw=1.8, ls="--", color="#555555", label=r"Uniform DOS: $f$")
ax2.plot(f, f**2, lw=2.3, color="#d62728", label=r"Lower bound (DOS piled at PZC): $f^2$")
ax2.set_xlabel(r"Charge Filling Fraction $f = Q / (C_{\max} V)$")
ax2.set_ylabel(r"Normalized Energy $E / (\frac{1}{2} C_{\max} V^2)$")
ax2.set_title("(b) Bathtub DOS-Placement Bounds")
ax2.legend(frameon=False, fontsize=8.5, loc="upper left")
ax2.grid(alpha=0.25)

plt.tight_layout()
plt.savefig("04_analysis_figures/out/fig1_sq_envelope_v02.png", dpi=300)
print("Saved: 04_analysis_figures/out/fig1_sq_envelope_v02.png")

"""
=============================================================================
MODUL: NEGF Chiral-Phonon-Activated Spin-Seebeck Effect (CPASS-NEGF)
Architektur-Baustein für: Spintronic.py
Theoretische Grundlage: Zhang et al. (2026), Gl. (1)-(15) & (S1)-(S53)
Erweiterung: NM-CI-Substrat Bilayer (d_film / d_ci), 5d-Iridium Spin-Memory-Loss
             (zeta_sml) & parameterfreie SMR-Lissajous-Modulation (cpass_mod)
=============================================================================
"""

import cmath
import math
import numpy as np

# Fundamentale Naturkonstanten (kompatibel mit Spintronic.py & Abschnitt 5F)
HBAR_SI = 1.054571817e-34                      # Reduziertes Plancksches Wirkungsquantum [Js]
H_PLANCK = 2.0 * math.pi * HBAR_SI             # Plancksches Wirkungsquantum h [Js]
E_CHARGE = 1.602176634e-19                     # Elementarladung [C]
M_ELEC = 9.1093837015e-31                      # Elektronenmasse [kg]
KB_BOLTZMANN = 1.380649e-23                    # Boltzmann-Konstante [J/K]
EPSILON_0 = 8.8541878128e-12                   # Elektrische Feldkonstante [F/m]
MU_0 = 4.0 * math.pi * 1e-7                    # Magnetische Feldkonstante [H/m]
C_LIGHT = 1.0 / math.sqrt(EPSILON_0 * MU_0)    # Vakuum-Lichtgeschwindigkeit [m/s]
Z_VAKUUM = math.sqrt(MU_0 / EPSILON_0)         # Vakuum-Wellenwiderstand Z_0 (~376.73 Ohm)
G_0_QUANTUM = (2.0 * (E_CHARGE ** 2)) / H_PLANCK  # Landauer-Quantenleitwert G_0 = 2*e^2/h [S]
ALPHA_QED = (E_CHARGE ** 2) / (2.0 * EPSILON_0 * H_PLANCK * C_LIGHT)  # Feinstrukturkonstante (~1/137.036)
KB_MEV_K = (KB_BOLTZMANN / E_CHARGE) * 1000.0  # k_B in [meV/K] (~0.086173 meV/K)


def trapz_integral(y_arr, dx):
    """Versionssichere Trapez-Integration für alle NumPy-Versionen."""
    if hasattr(np, "trapezoid"):
        return float(np.trapezoid(y_arr, dx=dx))
    return float(np.trapz(y_arr, dx=dx))


# =============================================================================
# 1. DYNAMISCHE PARAMETER-EXTRAKTION AUS MATERIAL_PROPERTIES & REGLERN
# =============================================================================
HCP_CA_IDEAL = math.sqrt(8.0 / 3.0)  # Ideale dichteste hcp-Kugelpackung (~1.632993)


def berechne_hcp_gitter_profil(material_prop, c_over_a_override=None):
    """
    Bestimmt die kristallographischen Kenngroessen der 2-atomigen hcp-Basis (P6_3/mmc):
      - Intrinsische uniaxiale Gitterstauchung eps_ca = ((c/a) - sqrt(8/3)) / sqrt(8/3)
      - Idealer (3*sqrt(3)/4) vs. realer (2*sqrt(3)/(c/a)^2) basaler Kanalflaechenfaktor.
    """
    mp = material_prop if isinstance(material_prop, dict) else {}
    d_atomic = float(mp.get("d_atomic", 2.034e-10))
    ist_hcp = bool(
        mp.get("ist_hcp", ("Ku" in mp) or (abs(d_atomic - 2.034e-10) < 1e-13))
    )
    if not ist_hcp:
        return {
            "ist_hcp": False,
            "c_over_a": HCP_CA_IDEAL,
            "eps_ca": 0.0,
            "geom_faktor_ideal": 1.0,
            "geom_faktor_real_ca": 1.0,
            "geom_faktor": 1.0,
        }

    ca_real = (
        float(c_over_a_override)
        if c_over_a_override is not None
        else float(mp.get("c_over_a", 1.623))
    )
    eps_ca = (ca_real - HCP_CA_IDEAL) / HCP_CA_IDEAL
    geom_ideal = 3.0 * math.sqrt(3.0) / 4.0
    geom_real = (2.0 * math.sqrt(3.0)) / (ca_real ** 2)
    # Nutzt standardmaessig 3*sqrt(3)/4 (synchron zu Spintronic.py), ausser c_over_a ist explizit gesetzt
    use_real = (c_over_a_override is not None) or ("c_over_a" in mp)
    return {
        "ist_hcp": True,
        "c_over_a": ca_real,
        "eps_ca": float(eps_ca),
        "geom_faktor_ideal": float(geom_ideal),
        "geom_faktor_real_ca": float(geom_real),
        "geom_faktor": float(geom_real if use_real else geom_ideal),
    }


def berechne_native_negf_parameter(
    material_prop, b_field_tesla=0.0, temp_celsius=50.0, aspect_ratio=0.333,
    d_film_m=None, d_ci_m=None, cluster_coverage=0.0, diam_m=0.3
):
    """
    Berechnet Hopping t, Phononen-Referenzenergie hbar*omega_0 und die dynamische
    hcp-Anisotropie-/Zeeman-Modulation inkl. asymmetrischer Bilayer-PMA:
      K_PMA,vol(cov) = (K_s,CI(d_ci) + K_s,0 + K_s,Ir * cov) / d_film
    """
    hcp_prof = berechne_hcp_gitter_profil(material_prop)
    d_atomic = float(material_prop.get("d_atomic", 2.034e-10))  # [m]
    omega_ph = float(material_prop.get("omega_ph", 5.5e13))     # [rad/s]

    t_joule = (HBAR_SI ** 2) / (2.0 * M_ELEC * (d_atomic ** 2))
    t_mev = (t_joule / E_CHARGE) * 1000.0
    cutoff_mev = ((HBAR_SI * omega_ph) / E_CHARGE) * 1000.0

    ku_0 = float(material_prop.get("Ku", 0.0))
    ms_0 = float(material_prop.get("Ms", 0.0))
    t_curie_c = float(material_prop.get("t_curie", 1115.0))

    zeeman_split_mev = 0.0
    k_eff = 0.0
    m_z_proj = 1.0
    d_srt_nm = 0.0

    if ms_0 > 0.0 and temp_celsius < t_curie_c:
        # Stetige thermische Skalierung bezogen auf Raumtemperatur (20 °C) bis T_Curie
        t_curie_k = t_curie_c + 273.15
        t_akt_k = max(4.0, float(temp_celsius) + 273.15)
        t_ref_k = 293.15
        if t_akt_k <= t_ref_k:
            m_therm = 1.0
        else:
            m_therm = math.sqrt(max(0.0, (t_curie_k - t_akt_k) / max(1.0, t_curie_k - t_ref_k)))
        k_therm = m_therm ** 3  # Callen-Callen-Skalierung K(T) / K(T_ref) ~ (M(T)/M_0)^3

        ms_val = ms_0 * m_therm
        ku_val = ku_0 * k_therm

        nz_demag = 1.0 / (1.0 + 2.7 * max(0.0, float(aspect_ratio)))
        e_demag = 0.5 * MU_0 * nz_demag * (ms_val ** 2)

        ist_duennfilm = (d_film_m is not None and float(d_film_m) > 0.0) or (float(aspect_ratio) < 1e-3)
        if hcp_prof["ist_hcp"] and ist_duennfilm:
            d_eff_pma = (
                float(d_film_m)
                if (d_film_m is not None and float(d_film_m) > 0.0)
                else max(1.0e-9, float(aspect_ratio) * max(1e-4, float(diam_m)))
            )
            cov = float(np.clip(float(cluster_coverage), 0.0, 1.0))
            hat_ci = True if d_ci_m is None else (float(d_ci_m) > 0.0)

            ks_ci = float(material_prop.get("Ks_ci_j_m2", 0.65e-3)) if hat_ci else 0.0
            ks_surf0 = float(material_prop.get("Ks_surf0_j_m2", 0.25e-3))
            ks_ir_add = float(material_prop.get("Ks_ir_j_m2", 0.95e-3)) * cov
            ks_total = (ks_ci + ks_surf0 + ks_ir_add) * k_therm

            k_pma_vol = ks_total / d_eff_pma
            if e_demag > ku_val:
                d_srt_nm = (ks_total / (e_demag - ku_val)) * 1e9
        else:
            k_pma_vol = 0.0

        k_eff = (ku_val + k_pma_vol) - e_demag
        m_z_proj = 1.0 if k_eff > 0.0 else max(0.1, 1.0 + k_eff / max(1e3, e_demag))

        mu_bohr_mev_t = 0.0578838  # [meV/T]
        b_int = float(b_field_tesla) + 0.01 * MU_0 * ms_val * m_z_proj
        zeeman_split_mev = mu_bohr_mev_t * b_int

    return {
        "t_mev": float(t_mev),
        "cutoff_mev": float(cutoff_mev),
        "d_atomic": d_atomic,
        "zeeman_split_mev": float(zeeman_split_mev),
        "k_eff_j_m3": float(k_eff),
        "m_z_proj": float(m_z_proj),
        "d_srt_nm": float(d_srt_nm),
        "ist_hcp": hcp_prof["ist_hcp"],
        "c_over_a": hcp_prof["c_over_a"],
        "eps_ca": hcp_prof["eps_ca"],
    }


def ermittle_effektiven_kegelwinkel_deg(regler_werte) -> float:
    """
    Synchronisiert den Bessel-Kegelwinkel cone_deg zwischen Spinmodul und 2D-Scheibengitter:
      - Explizit gesetztes cone_deg hat Vorrang.
      - Ohne cone_deg folgt der Kegel bei Schraegeinfall |theta_deg|;
        bei senkrechtem Einfall (theta_deg == 0) gilt cone_deg = 0° fuer ell = 0 (ebene Welle)
        bzw. 45° Axicon-Kegel fuer ell != 0 (damit J_|ell|(k_perp * r) nicht auf 0 kollabiert).
    """
    raw_cone = regler_werte.get("cone_deg", None)
    if raw_cone is not None and raw_cone != "":
        return abs(float(raw_cone))
    theta_geo = abs(float(regler_werte.get("theta_deg", 45.0)))
    ell = int(round(float(regler_werte.get("oam_ell", 1))))
    if theta_geo > 1e-6:
        return theta_geo
    return 0.0 if ell == 0 else 45.0


def berechne_poincare_stokes_zustand(regler_werte) -> dict:
    """Normierter Strahl-Stokes-Vektor s1^2 + s2^2 + s3^2 == 1 getrennt vom Dualpol-Koppler."""
    theta_pol_deg = float(regler_werte.get("theta_pol_deg", 45.0))
    sam_s3 = float(np.clip(float(regler_werte.get("sam_sigma", 1.0)), -1.0, 1.0))
    ell = int(round(float(regler_werte.get("oam_ell", 1))))
    p_lin = math.sqrt(max(0.0, 1.0 - sam_s3 * sam_s3))
    th_rad = math.radians(theta_pol_deg)
    s1 = p_lin * math.cos(2.0 * th_rad)
    s2 = p_lin * math.sin(2.0 * th_rad)
    coupler = math.sin(2.0 * th_rad)
    return {
        "s1": s1,
        "s2": s2,
        "s3": sam_s3,
        "norm_sq": s1 * s1 + s2 * s2 + sam_s3 * sam_s3,
        "coupler_chi": coupler,
        "j_z_hbar": float(ell) + sam_s3,
    }


def berechne_effektives_alpha_aus_reglern(regler_werte, material_prop, basis_alpha=5.0):
    """
    Koppelt den dimensionslosen Dissipationsparameter alpha der super-ohmschen
    Spektraldichte Gl. (11) an Dualpol-Koppler theta_pol_deg (Default 45°, entkoppelt
    von theta_deg), normiertes SAM [-1..1], OAM ell und synchronisiertes cone_deg.
    """
    theta_pol_deg = float(regler_werte.get("theta_pol_deg", 45.0))
    cone_deg = ermittle_effektiven_kegelwinkel_deg(regler_werte)
    ell = float(regler_werte.get("oam_ell", 1))
    sigma_sam = float(np.clip(float(regler_werte.get("sam_sigma", 1.0)), -1.0, 1.0))
    omega_rot = float(regler_werte.get("omega_rot", 0.0))
    diam_val = float(regler_werte.get("diam_val", 0.3))
    lambda_val = float(regler_werte.get("lambda_val", 0.1))
    gas_typ = str(regler_werte.get("gas_typ", "Argon"))
    gas_pressure_pa = float(regler_werte.get("gas_pressure_pa", 2.0))
    gamma_mech = float(material_prop.get("gamma_mech", 0.15))

    theta_pol_rad = math.radians(theta_pol_deg)
    cone_rad = math.radians(cone_deg)
    vortex_rot_boost = 1.0 + 0.25 * math.log1p(abs(omega_rot) / 300.0)

    chiral_proj = abs(math.sin(2.0 * theta_pol_rad))
    beth_drehimpuls = 0.5 * abs(ell + sigma_sam) * vortex_rot_boost

    # 1. Endlicher Scheibenquerschnitt & Bessel-Ring-Overlap (nur über cone_rad)
    radius_scheibe = max(1e-4, diam_val / 2.0)
    k_wave = (2.0 * math.pi) / max(1e-6, lambda_val)
    k_trans = k_wave * abs(math.sin(cone_rad))

    if abs(ell) < 1e-6:
        r_vortex_peak = 0.0
    else:
        r_vortex_peak = (abs(ell) + 0.8) / max(1e-4, k_trans)

    if r_vortex_peak > radius_scheibe:
        overlap_faktor = math.exp(
            -((r_vortex_peak - radius_scheibe) ** 2) / (2.0 * (0.25 * radius_scheibe) ** 2)
        )
    else:
        overlap_faktor = 1.0

    w_ref = 0.5 * lambda_val
    w_mode = min(radius_scheibe, max(w_ref, r_vortex_peak if r_vortex_peak > 0.0 else w_ref))
    ka_prod = max(1.0, k_wave * w_mode)
    apertur_faktor = (1.0 + 1.0 / (ka_prod ** 2)) / (1.0 + 1.0 / (math.pi ** 2))

    # 2. Iridium-Aerosol: Aktive Grenzflächen-Cluster & SPP-Nahfeldverstärkung
    ist_iridium_staub = ("Iridium" in gas_typ) or bool(regler_werte.get("is_dust", False))
    if ist_iridium_staub and gas_pressure_pa > 1e-3:
        eff_gamma = max(gamma_mech, 0.06)
        spp_boost = 1.0 + 0.50 * math.log1p(max(0.0, gas_pressure_pa))
    else:
        eff_gamma = gamma_mech
        spp_boost = 1.0

    norm_gamma = eff_gamma / 0.15
    return float(
        basis_alpha * norm_gamma * chiral_proj * beth_drehimpuls * overlap_faktor * apertur_faktor * spp_boost
    )


def berechne_spin_diffusions_skalierung(
    material_prop, d1_eff, sigma_aktuell=None, sigma_ref=None,
    d_film=None, cluster_coverage=0.0, d_cluster=5.0e-9, lambda_sd_ir=1.5e-9
):
    """
    Berechnet die dynamische Spin-Diffusionslänge lambda_sd(T) (Elliott-Yafet)
    und den Bilayer-Valet-Fert-Faktor über den aktiven Sensorfilm d_film
    (bei d_film=None oder <= 0 Fallback auf monolithisches d1_eff) inklusive
    oberflächenadsorbierter 5d-Iridium-Cluster-Adlayerschicht:
        x_tot = d_active / (2 * lambda_sd_eff) + (cov * d_cluster) / (2 * lambda_sd_ir)
        eta_spin = tanh(x_tot) / x_tot
    """
    lambda_sd_0 = float(material_prop.get("lambda_sd", 20.0e-9))  # [m] bei 20 °C

    if sigma_aktuell is not None and sigma_ref is not None and sigma_ref > 0.0:
        ey_faktor = float(np.clip(sigma_aktuell / sigma_ref, 0.15, 3.0))
    else:
        ey_faktor = 1.0

    lambda_sd_eff = max(0.5e-9, lambda_sd_0 * ey_faktor)
    d_active = (
        max(0.0, float(d1_eff))
        if (d_film is None or float(d_film) <= 0.0)
        else float(d_film)
    )
    cov = float(np.clip(cluster_coverage, 0.0, 1.0))
    x_sub = d_active / (2.0 * lambda_sd_eff)
    x_ir = (cov * max(0.0, float(d_cluster))) / (2.0 * max(0.5e-9, float(lambda_sd_ir)))
    x_tot = x_sub + x_ir
    eta_spin = 1.0 if x_tot < 1e-4 else (math.tanh(x_tot) / x_tot)

    return float(eta_spin), float(lambda_sd_eff)


def berechne_iridium_spin_memory_loss(cluster_coverage=0.0, delta_sml=0.35):
    """
    Grenzflächen-Spin-Memory-Loss (SML) durch Rashba-/5d-Spin-Bahn-Dephasierung
    an abgeschiedenen Iridium-Nanoclustern (vgl. Zhang et al. Abschn. S4):
        zeta_sml(cov) = exp(-delta_sml * cov) in (0, 1].
    """
    cov = float(np.clip(cluster_coverage, 0.0, 1.0))
    if cov <= 0.0:
        return 1.0
    return float(math.exp(-max(0.0, float(delta_sml)) * cov))

def berechne_smr_cpass_mod(theta_sh_eff, eta_spin, zeta_sml, u_cpass_volt, temp_ref_k):
    """
    Gerade (Damping-like, -c1) SMR-Halbachsenmodulation unter U_cpass -> -U_cpass
    Parameterfreie Spin-Hall-Magnetowiderstands-Modulation (SMR) der azimutalen
    Lissajous-Halbachse über die thermische Spannung V_th = k_B * T_0 / e
    """
    t_safe_k = max(4.0, float(temp_ref_k))
    v_thermal = (KB_BOLTZMANN * t_safe_k) / E_CHARGE
    arg = float(np.clip(abs(float(u_cpass_volt)) / max(1e-9, v_thermal), 0.0, 50.0))
    return float(
        0.5 * abs(float(theta_sh_eff)) * float(eta_spin) * float(zeta_sml) * math.tanh(arg)
    )

def berechne_wkb_ci_isolation(d_ci_m, d_film_m=None, d1_sub=0.1, phi_b_ev=1.2, m_eff_rel=0.40):
    """
    Elektrische WKB-Substratisolation über die chirale Isolator-Barriere d_ci
    exakt nach Abschnitt 5F (wkb_tunnel_prob & wkb_bilayer_isolation in Spintronic_Sammeltheorie.thy):
        kappa = sqrt(2 * m* * Phi_B) / hbar
        P_WKB(d_ci) = exp(-2 * kappa * d_ci)
        eta_iso(d_ci) = 1 - P_WKB(d_ci)
    Im monolithischen Modus (d_film_m=None oder <= 0) existiert keine separate
    Substrat-Kurzschlussschicht -> (1.0, 0.0).
    """
    if d_film_m is None or float(d_film_m) <= 0.0:
        return 1.0, 0.0

    m_eff = max(0.05, float(m_eff_rel)) * M_ELEC
    phi_b_j = max(0.05, float(phi_b_ev)) * E_CHARGE
    kappa = math.sqrt(2.0 * m_eff * phi_b_j) / HBAR_SI

    d_ci_val = float(d_ci_m) if d_ci_m is not None else 0.0
    if d_ci_val <= 0.0:
        # Direkter metallischer Kontakt ohne Oxidbarriere -> Volumen-Nebenschluss d_film / (d_sub + d_film)
        d_f = float(d_film_m)
        eta_shunt = d_f / max(1e-9, float(d1_sub) + d_f)
        return float(eta_shunt), 1.0

    exponent = 2.0 * kappa * d_ci_val
    p_wkb = 0.0 if exponent >= 700.0 else math.exp(-exponent)
    eta_iso = max(0.0, 1.0 - p_wkb)
    return float(eta_iso), float(p_wkb)


def berechne_fuchs_sondheimer_tinkham_schirmung(d_film_m, sigma_bulk, l_mfp_m=22.0e-9):
    """
    Parameterfreie Dünnschicht-Impedanzschirmung über Fuchs-Sondheimer-Grenzflächenstreuung
    und den Landauer-Quantenleitwert G_0 = 2*e^2/h exakt nach Abschnitt 5F
    (fuchs_sondheimer_G_sq & tinkham_G0_trans in Spintronic_Sammeltheorie.thy):
        G_sq(d_film) = (sigma_0 * d_film) * (d_film / ((3/8)*l_mfp + d_film))
        T_tinkham    = 1 / (1 + 2 * alpha_QED * (G_sq / G_0))^2
    """
    if d_film_m is None or float(d_film_m) <= 0.0:
        return {
            "G_sq": 0.0,
            "G_over_G0": 0.0,
            "T_tinkham": 1.0,
            "se_tinkham_db": 0.0,
        }

    d_f = float(d_film_m)
    sig0 = max(1.0, float(sigma_bulk))
    l_mfp = max(1.0e-10, float(l_mfp_m))
    kap_fs = d_f / ((3.0 / 8.0) * l_mfp + d_f)
    g_sq = (sig0 * d_f) * kap_fs
    g_over_g0 = g_sq / G_0_QUANTUM
    t_tinkham = 1.0 / ((1.0 + 2.0 * ALPHA_QED * g_over_g0) ** 2)
    se_db = -10.0 * math.log10(max(1e-30, t_tinkham))
    return {
        "G_sq": float(g_sq),
        "G_over_G0": float(g_over_g0),
        "T_tinkham": float(t_tinkham),
        "se_tinkham_db": float(se_db),
    }


def berechne_schelkunoff_mehrfachreflexion_db(d1_eff, delta_skin, sigma_dyn, z_wave=None):
    """
    Exakter evaneszenter Schelkunoff-Mehrfachreflexionsfaktor B_dB(chi) für dünne
    leitfähige Schilde (chi = d1 / delta_skin < 1, physikalischer Ersatz für die
    Sigmoid-Heuristik in Planck.py):
        M_B  = |1 - ((Z_w - Z_m) / (Z_w + Z_m))^2 * exp(-2*(1 + i)*chi)|
        B_dB = 20 * log10(M_B)   (< 0 dB für dünne Folien chi < 1, -> 0 dB für chi >> 1).
    """
    if (not math.isfinite(delta_skin)) or delta_skin <= 0.0 or d1_eff <= 0.0:
        return 0.0, 1.0
    chi = float(d1_eff) / float(delta_skin)
    if chi >= 15.0:
        return 0.0, 1.0

    z_w = float(Z_VAKUUM if z_wave is None else max(1e-6, float(z_wave)))
    z_m = complex(1.0, 1.0) / max(1e-12, float(sigma_dyn) * float(delta_skin))
    gamma_refl = (z_w - z_m) / (z_w + z_m)
    prop_2d = cmath.exp(complex(-2.0 * chi, -2.0 * chi))
    m_mult = max(1e-6, abs(1.0 - (gamma_refl ** 2) * prop_2d))
    b_db = 20.0 * math.log10(m_mult)
    return float(b_db), float(m_mult)


def berechne_kapitza_grenzflaechen_temperaturen(
    temp_front_k, temp_back_k, d1_eff, lambda_sd_eff, material_prop,
    ist_iridium_staub=False, cluster_coverage=0.0,
    d_ci=0.0, k_sub_solid=None, kappa_ci=1.3
):
    """
    Übersetzt die makroskopischen Scheibentemperaturen (temp_front_k, temp_back_k)
    unter Wahrung der Fourierschen Wärmestromkontinuität (q_front = const) auf die
    aktive NM-CI-Grenzfläche (T_L, T_R) inklusive isolierender CI-Pufferschicht d_ci.
    """
    rho_sub = float(material_prop.get("density", 8900.0))
    vs_sub = float(material_prop.get("v_sound", 4720.0))
    tau_ph = float(material_prop.get("tau_ph", 2.0e-12))
    t_melt_k = float(material_prop.get("t_melt", 1495.0)) + 273.15

    # 1. Intrinsische Phonon-Elektron-Kapitza-Länge ell_K0 an reiner Oberfläche
    ell_k0 = max(50.0e-9, 3.0 * vs_sub * tau_ph)

    # 2. Akustische Impedanzfehlanpassung bei Iridium-Nanoclustern (Z_Ir vs. Z_Substrat)
    if ist_iridium_staub:
        z_sub = rho_sub * vs_sub
        z_ir = 22560.0 * 4650.0  # Iridium [kg/(m^2*s)]
        r_akust = ((z_ir - z_sub) / max(1.0, z_ir + z_sub)) ** 2
        staub_faktor = 1.0 + (6.0 + 18.0 * r_akust) * (0.25 + 0.75 * float(cluster_coverage))
        ell_k_surf = ell_k0 * staub_faktor
    else:
        ell_k_surf = ell_k0

    # 3. Äquivalente thermische Kapitza-Länge der isolierenden CI-Barriere (z.B. Quarz/SiO2)
    if float(d_ci) > 0.0 and k_sub_solid is not None and float(k_sub_solid) > 0.0:
        ell_ci_eq = (float(k_sub_solid) / max(0.05, float(kappa_ci))) * float(d_ci)
    else:
        ell_ci_eq = 0.0

    ell_k = ell_k_surf + ell_ci_eq

    # 4. Thermischer Spannungsteiler zwischen aktiver Zone und Trägersubstrat d1_eff
    aktive_zone = ell_k + 2.0 * lambda_sd_eff
    teiler = aktive_zone / (max(1e-10, float(d1_eff)) + aktive_zone)

    T_L_eff = max(4.0, float(temp_back_k))
    dT_raw = (float(temp_front_k) - float(temp_back_k)) * teiler

    # Strikter Schmelzschutz passend zu Isabelle (T_R_eff < T_melt für T_L_eff < T_melt)
    dT_limit = min(400.0, max(0.0, t_melt_k - T_L_eff))
    if dT_limit <= 1e-12:
        dT_junction = 0.0
    else:
        dT_junction = dT_limit * math.tanh(dT_raw / dT_limit)
    T_R_eff = max(4.0, T_L_eff + dT_junction)

    return float(T_L_eff), float(T_R_eff), float(ell_k)


# =============================================================================
# 2. QUANTENSTATISTIK & SPEKTRALE FUNKTIONEN
# =============================================================================
def fermi_dirac(energy_mev, mu_mev, temp_kelvin):
    """Fermi-Dirac-Verteilung f_L(E) nach Gl. (4) & (S35)."""
    if temp_kelvin <= 1e-3:
        return np.where(energy_mev <= mu_mev, 1.0, 0.0)
    arg = np.clip((energy_mev - mu_mev) / (KB_MEV_K * temp_kelvin), -500.0, 500.0)
    return 1.0 / (np.exp(arg) + 1.0)


def bose_einstein(omega_mev, temp_kelvin):
    """Bose-Einstein-Verteilung n_R(omega) nach Gl. (10) & (S37)."""
    if temp_kelvin <= 1e-3:
        return np.zeros_like(omega_mev)
    arg = np.clip(omega_mev / (KB_MEV_K * temp_kelvin), 1e-5, 500.0)
    return 1.0 / np.expm1(arg)


def super_ohmische_spektraldichte(omega_mev, cutoff_mev, alpha_val):
    """
    Super-ohmsche Spektraldichte J_R(omega) des chiralen Isolators
    nach Gl. (11) und Gl. (S36): J_R(w) = alpha * hbar * (w^3 / w_0^2) * exp(-w / w_0).
    """
    w_pos = np.maximum(0.0, omega_mev)
    return alpha_val * ((w_pos ** 3) / (cutoff_mev ** 2)) * np.exp(-w_pos / cutoff_mev)

def berechne_hcp_komplexen_phonon_propagator(
    omega_mev, cutoff_mev, alpha_val, material_prop=None, strain_fvk=0.0, enable_hcp_scba=True
):
    """
    Baut den komplexen retardierten Phononen-Propagator Sigma_R^r(w) = Delta_R(w) - 0.5j*Gamma_R(w):
      - Grundton-Kontinuum Gl. (11) mit Grueneisen-Frequenzverschiebung hw_eff = hw_0*(1 - gamma*eps_fvk)
      - Zweiatomige optische hcp-E_2g-Oberschwingungen (m = 2, 3) mit super-ohmschem Formfaktor
        Phi_m(w) = (w/Omega_m)^2 / (1 + (w/Omega_m)^2), strikt Gamma_R > 0 und kausalem Realteil Delta_R.
    """
    mp = material_prop if isinstance(material_prop, dict) else {}
    hcp_prof = berechne_hcp_gitter_profil(mp)
    gamma_mech = float(mp.get("gamma_mech", 0.15))

    cutoff_eff = float(cutoff_mev) * max(0.5, 1.0 - gamma_mech * float(strain_fvk))
    w_pos = np.maximum(0.0, np.asarray(omega_mev, dtype=float))
    gamma_base = super_ohmische_spektraldichte(w_pos, cutoff_eff, alpha_val)

    if (not enable_hcp_scba) or (not hcp_prof["ist_hcp"]) or alpha_val <= 1e-12:
        return gamma_base, np.zeros_like(w_pos), cutoff_eff

    eps_ca_abs = abs(hcp_prof["eps_ca"])
    overtone_specs = (
        (2.0, (gamma_mech ** 2) * (1.0 + 2.0 * eps_ca_abs)),
        (3.0, (gamma_mech ** 3) * (1.0 + 3.0 * eps_ca_abs)),
    )
    d_opt_r = np.zeros_like(w_pos, dtype=complex)
    for m_harm, weight_m in overtone_specs:
        om_m = m_harm * cutoff_eff
        gam_m = 0.25 * cutoff_eff  # Dispersionsbreite des optischen hcp-E_2g-Zweigs (aliasfrei auf n=201)
        u_sq = (w_pos / max(1e-9, om_m)) ** 2
        phi_chiral = u_sq / (1.0 + u_sq)
        g_sq = weight_m * float(alpha_val) * (cutoff_eff ** 2)
        d_m = (1.0 / (w_pos - om_m + 1j * gam_m)) - (1.0 / (w_pos + om_m + 1j * gam_m))
        d_opt_r = d_opt_r + (g_sq * phi_chiral) * d_m

    gamma_tot = gamma_base + np.maximum(0.0, -2.0 * np.imag(d_opt_r))
    delta_real = np.real(d_opt_r)
    return gamma_tot, delta_real, cutoff_eff

# =============================================================================
# 3. SELBSTKONSISTENTER NEGF-SCBA-KERNLÖSER
# =============================================================================
class CPASS_NEGF_Solver:
    """
    Löst das gekoppelte Dyson-Keldysh-Gleichungssystem Gl. (5)-(10) bzw.
    (S23)-(S38) in der selbstkonsistenten Bornschen Näherung (SCBA).
    """
    def __init__(self, material_prop, alpha_kopplung=5.0, b_field_tesla=0.0,
                 temp_celsius=50.0, aspect_ratio=0.333, n_grid=401,
                 strain_fvk=0.0, enable_hcp_scba=True,
                 d_film_m=None, d_ci_m=None, cluster_coverage=0.0):
        self._d_film_m = d_film_m
        self._d_ci_m = d_ci_m
        self._cluster_coverage = float(cluster_coverage)
        params = berechne_native_negf_parameter(
            material_prop, b_field_tesla, temp_celsius, aspect_ratio,
            d_film_m=self._d_film_m, d_ci_m=self._d_ci_m,
            cluster_coverage=self._cluster_coverage,
        )
        self.t_mev = params["t_mev"]
        self.cutoff_mev = params["cutoff_mev"]
        self.d_atomic = params["d_atomic"]
        self.zeeman_mev = params["zeeman_split_mev"]
        self.k_eff_j_m3 = params["k_eff_j_m3"]
        self.m_z_proj = params["m_z_proj"]
        self.d_srt_nm = params["d_srt_nm"]
        self.ist_hcp = params["ist_hcp"]
        self.alpha = alpha_kopplung
        self.strain_fvk = float(strain_fvk)
        self.enable_hcp_scba = bool(enable_hcp_scba)
        self._material_prop = material_prop
        self._aspect_ratio = aspect_ratio

        self._base_n_grid = max(51, int(n_grid))
        self._base_e_min = -4.0 * self.cutoff_mev
        self._base_e_max = 8.0 * self.cutoff_mev
        self._base_dE = (self._base_e_max - self._base_e_min) / float(self._base_n_grid - 1)
        self._baue_energiegitter(self._base_e_max, self._base_n_grid)
        self._sichere_energiegitter_abdeckung(T_L=float(temp_celsius) + 273.15, mu_L=15.0)

    def _baue_energiegitter(self, e_max_ziel, n_pts_ziel):
        self.n_pts = int(n_pts_ziel)
        self.energy_grid = np.linspace(self._base_e_min, float(e_max_ziel), self.n_pts)
        self.dE = float(self.energy_grid[1] - self.energy_grid[0])
        self.max_k_shift = min(self.n_pts - 1, int(round(7.0 * self.cutoff_mev / self.dE)))
        self.k_indices = np.arange(1, self.max_k_shift + 1, dtype=int)
        self.omega_grid = self.k_indices * self.dE

    def _sichere_energiegitter_abdeckung(self, T_L, mu_L):
        """
        Hochtemperatur-Energiegitter-Guard (Baustein 2B, Abschnitt 2.3):
        Solange mu_L + 4*k_B*T_L + hbar*omega_0 <= 8*hbar*omega_0 (bei Kobalt bis T_L ~ 750 K),
        bleibt das Standardgitter [-4*hw0, 8*hw0] unverändert. Oberhalb von ~750 K wachsen
        e_max und n_pts proportional bei konstantem dE (~0.03*hw0) bis max. 4*t_hop mit.
        """
        e_upper_active = float(mu_L) + 4.0 * (KB_MEV_K * max(0.0, float(T_L))) + self.cutoff_mev
        if e_upper_active <= self._base_e_max:
            if self.n_pts != self._base_n_grid:
                self._baue_energiegitter(self._base_e_max, self._base_n_grid)
            return False

        ziel_max = min(4.0 * self.t_mev, e_upper_active + self.cutoff_mev)
        if ziel_max <= float(self.energy_grid[-1]) + 1e-9:
            return True

        n_neu = max(self._base_n_grid, int(round((ziel_max - self._base_e_min) / self._base_dE)) + 1)
        e_max_exakt = self._base_e_min + float(n_neu - 1) * self._base_dE
        self._baue_energiegitter(e_max_exakt, n_neu)
        return True

    def _berechne_linke_zuleitung(self):
        """
        Exakte analytische Oberflächen-Selbstenergie Sigma_L^r(E) der 1D-Kette
        nach Gl. (S52) mit Vor-Ort-Energie 2t und Band [0, 4t].
        """
        E = self.energy_grid
        t = self.t_mev
        x = (E - 2.0 * t) / (2.0 * t)

        real_part = (E - 2.0 * t) / 2.0
        imag_part = np.zeros_like(E)

        in_band = np.abs(x) < 1.0
        imag_part[in_band] = -t * np.sqrt(1.0 - x[in_band] ** 2)

        out_low = x <= -1.0
        real_part[out_low] = (E[out_low] - 2.0 * t) / 2.0 + t * np.sqrt(x[out_low] ** 2 - 1.0)
        out_high = x >= 1.0
        real_part[out_high] = (E[out_high] - 2.0 * t) / 2.0 - t * np.sqrt(x[out_high] ** 2 - 1.0)

        Sigma_L_r = real_part + 1j * imag_part
        Gamma_L = -2.0 * np.imag(Sigma_L_r)
        return Sigma_L_r, Gamma_L

    def loese_selbstkonsistentes_system(self, T_L, T_R, mu_L=1.0, ed_shift=0.0, max_iter=40, tol=1e-7, mix=0.4, strain_fvk=None):
        """
        Löst die gekoppelten Gleichungen (5)-(10) bzw. (S23)-(S34) selbstkonsistent
        und weist Kausalitäts-Klemmung (scba_clip_res) sowie Stromerhaltung aus.
        """
        if self.alpha <= 1e-12:
            null_arr = np.zeros_like(self.energy_grid)
            return {
                "I_s_mev": 0.0, "I_s_dn_mev": 0.0, "I_ph_mev": 0.0, "xi_integral": 0.0,
                "J_eff": null_arr, "J_s_spectrum": null_arr, "J_s_dn_spectrum": null_arr,
                "energy_grid": self.energy_grid, "converged": True, "iterations": 0,
                "scba_clip_res": 0.0, "conservation_res": 0.0,
                "grid_conservation_res": 0.0, "fixed_point_diff": 0.0,
                "spin_phase_rad": 0.0, "spin_scatter_phase_rad": 0.0,
                "grid_n_pts": self.n_pts, "grid_e_max_mev": float(self.energy_grid[-1]),
                "grid_expanded": False, "re_sigma_ph_up_mu_mev": 0.0, "re_sigma_ph_dn_mu_mev": 0.0,
                "effective_cutoff_mev": float(self.cutoff_mev), "hcp_scba_active": bool(self.ist_hcp and self.enable_hcp_scba),
            }

        grid_expanded = self._sichere_energiegitter_abdeckung(T_L=T_L, mu_L=mu_L)

        # 1. Linke elektronische Zuleitung (NM) inkl. auslöschungsfreiem (1 - f_L)
        Sigma_L_r, Gamma_L = self._berechne_linke_zuleitung()
        in_band = Gamma_L > 0.0
        f_L = fermi_dirac(self.energy_grid, mu_L, T_L)
        if T_L <= 1e-3:
            one_minus_f_L = np.where(self.energy_grid <= mu_L, 0.0, 1.0)
        else:
            arg_f = np.clip((self.energy_grid - mu_L) / (KB_MEV_K * T_L), -500.0, 500.0)
            one_minus_f_L = 1.0 / (1.0 + np.exp(-arg_f))

        Sigma_L_lesser = 1j * f_L * Gamma_L
        Sigma_L_greater = -1j * one_minus_f_L * Gamma_L

        # 2. Rechtes chirales Phononen-Reservoir (CI) nach Gl. (S36)-(S37) inkl. komplexer hcp-E_2g-Oberschwingungen
        akt_strain = self.strain_fvk if strain_fvk is None else float(strain_fvk)
        Gamma_R, Delta_R, cutoff_eff = berechne_hcp_komplexen_phonon_propagator(
            self.omega_grid, self.cutoff_mev, self.alpha,
            material_prop=self._material_prop,
            strain_fvk=akt_strain,
            enable_hcp_scba=self.enable_hcp_scba,
        )
        n_R = bose_einstein(self.omega_grid, T_R)
        Sigma_R_lesser = -1j * n_R * Gamma_R
        Sigma_R_greater = -1j * (n_R + 1.0) * Gamma_R
        Sigma_R_r = Delta_R - 0.5j * Gamma_R
        Sigma_R_a = Delta_R + 0.5j * Gamma_R

        # 3. Vor-Ort-Hamiltonian H_dot = 2t + ed_shift (+/- Zeeman)
        H_dot_up = 2.0 * self.t_mev + ed_shift - 0.5 * self.zeeman_mev
        H_dot_dn = 2.0 * self.t_mev + ed_shift + 0.5 * self.zeeman_mev

        # 4. Initialisierung mit wechselwirkungsfreien Green-Funktionen g^r, g^<, g^>
        pole_guard = np.where(in_band, 0.0, 1j * 1e-6)
        G_up_r = 1.0 / (self.energy_grid - H_dot_up - Sigma_L_r + pole_guard)
        G_dn_r = 1.0 / (self.energy_grid - H_dot_dn - Sigma_L_r + pole_guard)

        G_up_lesser = (np.abs(G_up_r) ** 2) * Sigma_L_lesser
        G_up_greater = (np.abs(G_up_r) ** 2) * Sigma_L_greater
        G_dn_lesser = (np.abs(G_dn_r) ** 2) * Sigma_L_lesser
        G_dn_greater = (np.abs(G_dn_r) ** 2) * Sigma_L_greater

        Bar_Sigma_up_lesser = np.zeros(self.n_pts, dtype=complex)
        Bar_Sigma_up_greater = np.zeros(self.n_pts, dtype=complex)
        Bar_Sigma_dn_lesser = np.zeros(self.n_pts, dtype=complex)
        Bar_Sigma_dn_greater = np.zeros(self.n_pts, dtype=complex)
        Bar_Sigma_up_r = np.zeros(self.n_pts, dtype=complex)
        Bar_Sigma_dn_r = np.zeros(self.n_pts, dtype=complex)
        im_up_r = np.zeros(self.n_pts, dtype=float)
        im_dn_r = np.zeros(self.n_pts, dtype=float)

        converged = False
        iters_done = 0
        diff = 0.0

        # 5. Selbstkonsistente Bornsche Schleife (SCBA)
        for it in range(1, max_iter + 1):
            iters_done = it

            Bar_Sigma_up_greater = 1j * self._faltung_shift(G_dn_greater, Sigma_R_greater, sign_shift=-1)
            Bar_Sigma_up_lesser = 1j * self._faltung_shift(G_dn_lesser, Sigma_R_lesser, sign_shift=-1)
            raw_up_r = 1j * (
                self._faltung_shift(G_dn_r, Sigma_R_lesser, sign_shift=-1)
                + self._faltung_shift(G_dn_greater, Sigma_R_r, sign_shift=-1)
            )
            im_up_r = np.real((Bar_Sigma_up_greater - Bar_Sigma_up_lesser) / 2j)
            Bar_Sigma_up_r = np.real(raw_up_r) + 1j * np.minimum(0.0, im_up_r)

            Bar_Sigma_dn_greater = 1j * self._faltung_shift(G_up_greater, Sigma_R_lesser, sign_shift=+1)
            Bar_Sigma_dn_lesser = 1j * self._faltung_shift(G_up_lesser, Sigma_R_greater, sign_shift=+1)
            raw_dn_r = 1j * (
                self._faltung_shift(G_up_r, Sigma_R_lesser, sign_shift=+1)
                + self._faltung_shift(G_up_lesser, Sigma_R_a, sign_shift=+1)
            )
            im_dn_r = np.real((Bar_Sigma_dn_greater - Bar_Sigma_dn_lesser) / 2j)
            Bar_Sigma_dn_r = np.real(raw_dn_r) + 1j * np.minimum(0.0, im_dn_r)

            G_up_r_new = 1.0 / (self.energy_grid - H_dot_up - Sigma_L_r - Bar_Sigma_up_r + pole_guard)
            G_dn_r_new = 1.0 / (self.energy_grid - H_dot_dn - Sigma_L_r - Bar_Sigma_dn_r + pole_guard)

            diff = max(
                float(np.max(np.abs(G_up_r_new - G_up_r))),
                float(np.max(np.abs(G_dn_r_new - G_dn_r))),
            )

            G_up_r = (1.0 - mix) * G_up_r + mix * G_up_r_new
            G_dn_r = (1.0 - mix) * G_dn_r + mix * G_dn_r_new

            abs_G_up_sq = np.abs(G_up_r) ** 2
            abs_G_dn_sq = np.abs(G_dn_r) ** 2

            G_up_lesser = abs_G_up_sq * (Sigma_L_lesser + Bar_Sigma_up_lesser)
            G_up_greater = abs_G_up_sq * (Sigma_L_greater + Bar_Sigma_up_greater)
            G_dn_lesser = abs_G_dn_sq * (Sigma_L_lesser + Bar_Sigma_dn_lesser)
            G_dn_greater = abs_G_dn_sq * (Sigma_L_greater + Bar_Sigma_dn_greater)

            if diff < tol:
                converged = True
                break

        # 6. Effektive Spektraldichte J_eff(E) und Integral xi nach Gl. (13) & (14)
        J_eff = np.real(1j * f_L * Bar_Sigma_up_greater + 1j * one_minus_f_L * Bar_Sigma_up_lesser)
        xi_integral = trapz_integral(J_eff, self.dE)

        # 7. Elektronischer Spinstrom I_s (up & dn) nach Gl. (12) bzw. (S38)
        abs_G_up_sq = np.abs(G_up_r) ** 2
        J_s_spectrum = abs_G_up_sq * J_eff * Gamma_L
        I_s_mev = trapz_integral(J_s_spectrum, self.dE) / (2.0 * math.pi)

        J_eff_dn = np.real(1j * f_L * Bar_Sigma_dn_greater + 1j * one_minus_f_L * Bar_Sigma_dn_lesser)
        abs_G_dn_sq = np.abs(G_dn_r) ** 2
        J_s_dn_spectrum = abs_G_dn_sq * J_eff_dn * Gamma_L
        I_s_dn_mev = trapz_integral(J_s_dn_spectrum, self.dE) / (2.0 * math.pi)

        # 8. Phononischer Drehimpulsstrom I_ph nach Gl. (S47) & Diagnose-Residuen
        ph_bracket = np.real(2.0 * f_L * np.imag(Bar_Sigma_up_r) - 1j * Bar_Sigma_up_lesser)
        J_ph_spectrum = -abs_G_up_sq * Gamma_L * ph_bracket
        I_ph_mev = trapz_integral(J_ph_spectrum, self.dE) / (2.0 * math.pi)

        scba_clip_res = float(max(0.0, float(np.max(im_up_r)), float(np.max(im_dn_r))))
        conservation_res = float(abs(I_s_mev - I_ph_mev))
        grid_conservation_res = float(abs(I_s_mev + I_s_dn_mev))

        idx_mu = int(np.argmin(np.abs(self.energy_grid - mu_L)))
        spin_phase_rad = float(np.angle(G_up_r[idx_mu] * np.conj(G_dn_r[idx_mu])))

        ph_skew_raw = float(np.angle(Bar_Sigma_up_r[idx_mu] * np.conj(Bar_Sigma_dn_r[idx_mu])))
        xi_weight = math.tanh(abs(xi_integral) / max(1e-6, cutoff_eff))
        spin_scatter_phase_rad = ph_skew_raw * xi_weight

        return {
            "I_s_mev": float(I_s_mev),
            "I_s_dn_mev": float(I_s_dn_mev),
            "I_ph_mev": float(I_ph_mev),
            "xi_integral": float(xi_integral),
            "J_eff": J_eff,
            "J_s_spectrum": J_s_spectrum,
            "J_s_dn_spectrum": J_s_dn_spectrum,
            "energy_grid": self.energy_grid,
            "converged": converged,
            "iterations": iters_done,
            "scba_clip_res": scba_clip_res,
            "conservation_res": conservation_res,
            "grid_conservation_res": grid_conservation_res,
            "fixed_point_diff": float(diff),
            "spin_phase_rad": spin_phase_rad,
            "spin_scatter_phase_rad": spin_scatter_phase_rad,
            "re_sigma_ph_up_mu_mev": float(np.real(Bar_Sigma_up_r[idx_mu])),
            "re_sigma_ph_dn_mu_mev": float(np.real(Bar_Sigma_dn_r[idx_mu])),
            "effective_cutoff_mev": float(cutoff_eff),
            "hcp_scba_active": bool(self.ist_hcp and self.enable_hcp_scba),
            "grid_n_pts": self.n_pts,
            "grid_e_max_mev": float(self.energy_grid[-1]),
            "grid_expanded": bool(grid_expanded),
        }

    def _faltung_shift(self, g_arr, weight_omega, sign_shift):
        """
        Berechnet das exakte Integral int (d_omega / 2*pi) g(E + sign_shift * hbar*omega) * W(omega)
        über exakte C-vektorisierte Indexverschiebung k auf dem synchronisierten Gitter
        (erhält die diskrete 5G.2-Index-Adjungiertheit grid_shift_index_adjoint).
        """
        n = self.n_pts
        k_max = self.max_k_shift
        if k_max <= 0 or len(weight_omega) == 0:
            return np.zeros(n, dtype=complex)

        w_clean = np.where(np.abs(weight_omega) >= 1e-18, weight_omega, 0.0)
        if not np.any(w_clean):
            return np.zeros(n, dtype=complex)

        kernel = np.empty(k_max + 1, dtype=complex)
        kernel[0] = 0.0
        kernel[1 : k_max + 1] = w_clean[:k_max]
        prefactor = self.dE / (2.0 * math.pi)

        if sign_shift == -1:
            return np.convolve(g_arr, kernel, mode="full")[:n] * prefactor
        return np.convolve(g_arr, kernel[::-1], mode="full")[k_max : k_max + n] * prefactor

    def aktualisiere_betriebspunkt(
        self, b_field_tesla=0.0, temp_celsius=50.0, alpha_neu=None,
        strain_fvk=None, cluster_coverage=None
    ):
        """Aktualisiert Zeeman/PMA (inkl. Ir-Bedeckung), alpha und Dehnung ohne Gitter-Neuaufbau."""
        if cluster_coverage is not None:
            self._cluster_coverage = float(cluster_coverage)
        params = berechne_native_negf_parameter(
            self._material_prop, b_field_tesla, temp_celsius, self._aspect_ratio,
            d_film_m=self._d_film_m, d_ci_m=self._d_ci_m,
            cluster_coverage=self._cluster_coverage,
        )
        self.zeeman_mev = params["zeeman_split_mev"]
        self.k_eff_j_m3 = params["k_eff_j_m3"]
        self.m_z_proj = params["m_z_proj"]
        self.d_srt_nm = params["d_srt_nm"]
        if alpha_neu is not None:
            self.alpha = float(alpha_neu)
        if strain_fvk is not None:
            self.strain_fvk = float(strain_fvk)

    def berechne_dioden_kennlinie(
        self, T_0, delta_T_array, mu_L=1.0, ed_shift=0.0, chiral_helicity_sign=1.0
    ):
        """
        Berechnet I_s(Delta_T), xi(Delta_T) vorzeichenrichtig inkl. Polarisations-/SAM-/OAM-Paritaet
        und das Dioden-Gleichrichtungsverhaeltnis eta(Delta_T) = |I_s(+Delta_T) / I_s(-Delta_T)| [Gl. 15].
        """
        dt_arr = np.asarray(delta_T_array, dtype=float)
        sgn = float(chiral_helicity_sign)
        if abs(sgn) <= 1e-12 or self.alpha <= 1e-12:
            null_arr = np.zeros_like(dt_arr)
            eta_null = {float(dT): 1.0 for dT in dt_arr if dT > 0}
            return {
                "delta_T": dt_arr,
                "I_s_mev": null_arr,
                "xi_integral": null_arr,
                "rectification_eta": eta_null,
            }

        i_s_list, xi_list = [], []
        for dT in dt_arr:
            T_L = max(5.0, T_0 + 0.5 * dT)
            T_R = max(5.0, T_0 - 0.5 * dT)
            res = self.loese_selbstkonsistentes_system(T_L, T_R, mu_L=mu_L, ed_shift=ed_shift)
            i_s_list.append(res["I_s_mev"] * sgn)
            xi_list.append(res["xi_integral"] * sgn)

        i_s_arr = np.array(i_s_list, dtype=float)
        xi_arr = np.array(xi_list, dtype=float)

        eta_dict = {}
        for idx, dT in enumerate(dt_arr):
            if dT > 0:
                neg_matches = np.where(np.isclose(dt_arr, -dT, atol=1e-5))[0]
                if len(neg_matches) > 0:
                    num = abs(i_s_arr[idx])
                    denom = abs(i_s_arr[neg_matches[0]])
                    eta_dict[float(dT)] = (
                        1.0 if (num <= 1e-14 and denom <= 1e-14) else float(num / max(1e-15, denom))
                    )

        return {
            "delta_T": dt_arr,
            "I_s_mev": i_s_arr,
            "xi_integral": xi_arr,
            "rectification_eta": eta_dict,
        }


# =============================================================================
# 4. ZUSTANDSFREIE PORT- & BRÜCKEN-FUNKTION FÜR SPINTRONIC.py
# =============================================================================
def evaluiere_cpass_negf_aus_reglern(
    regler_werte, material_prop, temp_front_k, temp_back_k,
    sigma_quasiparticles, b_total_tesla=0.0, psi_sq_condensate=0.0,
    mu_L_mev=15.0, ed_shift_mev=0.0,
    sigma_ref=None, cluster_coverage=None, beta_phi_rand=0.0, k_sub_solid=None,
    strain_fvk=0.0
):
    """
    Zustandsfreie Referenz- und Port-Schnittstelle (synchron zur Zeitschleife in Spintronic.py):
    - T_L entspricht der kühleren Metallrückseite (temp_back_k)
    - T_R entspricht der heißen, plasmaangeregten Vorderseite (temp_front_k)
    """
    d1_val = float(regler_werte.get("d1_val", 0.1))
    diam_val = float(regler_werte.get("diam_val", 0.3))
    d_film_nm = float(regler_werte.get("d_film_nm", 10.0))
    d_ci_nm = float(regler_werte.get("d_ci_nm", 500.0))
    d_film_m = (d_film_nm * 1e-9) if d_film_nm > 0.0 else None
    d_ci_m = max(0.0, d_ci_nm) * 1e-9
    aspect_ratio = (d_film_m if d_film_m is not None else d1_val) / max(1e-4, diam_val)

    alpha_eff = berechne_effektives_alpha_aus_reglern(regler_werte, material_prop)

    ist_staub = ("Iridium" in str(regler_werte.get("gas_typ", ""))) or bool(regler_werte.get("is_dust", False))
    cov_eff = (
        (0.5 if ist_staub else 0.0)
        if cluster_coverage is None
        else float(np.clip(cluster_coverage, 0.0, 1.0))
    )

    eta_spin, lambda_sd_eff = berechne_spin_diffusions_skalierung(
        material_prop, d1_val, sigma_aktuell=sigma_quasiparticles, sigma_ref=sigma_ref,
        d_film=d_film_m, cluster_coverage=(cov_eff if ist_staub else 0.0)
    )
    zeta_sml = berechne_iridium_spin_memory_loss(cov_eff if ist_staub else 0.0)
    eta_iso_wkb, p_wkb = berechne_wkb_ci_isolation(d_ci_m, d_film_m=d_film_m, d1_sub=d1_val)
    tinkham_info = berechne_fuchs_sondheimer_tinkham_schirmung(d_film_m, sigma_quasiparticles)
    k_est = (
        float(k_sub_solid)
        if k_sub_solid is not None
        else max(1.5, float(sigma_quasiparticles) * float(temp_back_k) * 2.44e-8)
    )
    T_L_eff, T_R_eff, ell_k = berechne_kapitza_grenzflaechen_temperaturen(
        temp_front_k, temp_back_k, d1_val, lambda_sd_eff, material_prop,
        ist_iridium_staub=ist_staub, cluster_coverage=cov_eff,
        d_ci=d_ci_m, k_sub_solid=k_est
    )

    temp_mean_k = 0.5 * (T_L_eff + T_R_eff)
    temp_mean_c = temp_mean_k - 273.15

    solver = CPASS_NEGF_Solver(
        material_prop=material_prop,
        alpha_kopplung=alpha_eff,
        b_field_tesla=b_total_tesla,
        temp_celsius=temp_mean_c,
        aspect_ratio=aspect_ratio,
        strain_fvk=strain_fvk,
        d_film_m=d_film_m,
        d_ci_m=d_ci_m,
        cluster_coverage=(cov_eff if ist_staub else 0.0),
    )
    res = solver.loese_selbstkonsistentes_system(
        T_L=T_L_eff, T_R=T_R_eff, mu_L=mu_L_mev, ed_shift=ed_shift_mev
    )

    theta_pol_deg = float(regler_werte.get("theta_pol_deg", 45.0))
    ell_cpass = float(regler_werte.get("oam_ell", 1))
    sam_cpass = float(np.clip(float(regler_werte.get("sam_sigma", 1.0)), -1.0, 1.0))
    s2th = math.sin(2.0 * math.radians(theta_pol_deg))
    chiral_sign = math.copysign(1.0, s2th) if abs(s2th) > 1e-9 else 0.0
    helicity_sign = math.copysign(1.0, ell_cpass + sam_cpass) if abs(ell_cpass + sam_cpass) > 1e-9 else 0.0

    i_s_joule = (-res["I_s_mev"]) * 1e-3 * E_CHARGE * chiral_sign * helicity_sign
    hcp_prof = berechne_hcp_gitter_profil(material_prop)
    geom_faktor = hcp_prof["geom_faktor"]
    J_L_si = i_s_joule / (geom_faktor * (solver.d_atomic ** 2))

    theta_sh_sub = float(material_prop.get("theta_sh", 0.02))
    theta_sh_eff = ((1.0 - cov_eff) * theta_sh_sub + cov_eff * 0.12) if ist_staub else theta_sh_sub

    j_spin_eq = (J_L_si / HBAR_SI) * E_CHARGE
    e_cpass_raw = (theta_sh_eff / max(1e3, sigma_quasiparticles)) * j_spin_eq
    london_screening = max(0.01, 1.0 - psi_sq_condensate)
    E_cpass = e_cpass_raw * eta_spin * zeta_sml * eta_iso_wkb * london_screening

    beta_clamped = min(0.95, abs(float(beta_phi_rand)))
    umfang_eff = (math.pi * diam_val) / math.sqrt(1.0 - beta_clamped ** 2)
    U_cpass = E_cpass * umfang_eff
    cpass_mod = berechne_smr_cpass_mod(theta_sh_eff, eta_spin, zeta_sml, U_cpass, temp_mean_k)

    return {
        "J_L": float(J_L_si),
        "E_cpass": float(E_cpass),
        "U_cpass": float(U_cpass),
        "cpass_mod": float(cpass_mod),
        "eta_spin": eta_spin,
        "zeta_sml": zeta_sml,
        "eta_iso_wkb": eta_iso_wkb,
        "p_wkb": p_wkb,
        "se_tinkham_db": tinkham_info["se_tinkham_db"],
        "lambda_sd_nm": lambda_sd_eff * 1e9,
        "ell_k_nm": ell_k * 1e9,
        "I_s_mev": res["I_s_mev"],
        "I_ph_mev": res["I_ph_mev"],
        "xi_integral": res["xi_integral"],
        "alpha_eff": alpha_eff,
        "t_mev": solver.t_mev,
        "cutoff_mev": solver.cutoff_mev,
        "scba_clip_res": res["scba_clip_res"],
        "conservation_res": res["conservation_res"],
        "I_s_dn_mev": res["I_s_dn_mev"],
        "grid_conservation_res": res["grid_conservation_res"],
        "fixed_point_diff": res["fixed_point_diff"],
        "spin_phase_rad": res["spin_phase_rad"],
        "spin_scatter_phase_rad": res["spin_scatter_phase_rad"],
        "J_s_dn_spectrum": res["J_s_dn_spectrum"],
        "hcp_scba_active": res["hcp_scba_active"],
        "hcp_c_over_a": hcp_prof["c_over_a"],
        "hcp_eps_ca": hcp_prof["eps_ca"],
        "geom_faktor_ideal": hcp_prof["geom_faktor_ideal"],
        "geom_faktor_real_ca": hcp_prof["geom_faktor_real_ca"],
        "effective_cutoff_mev": res["effective_cutoff_mev"],
        "re_sigma_ph_up_mu_mev": res["re_sigma_ph_up_mu_mev"],
        "re_sigma_ph_dn_mu_mev": res["re_sigma_ph_dn_mu_mev"],
    }

def berechne_quantenport_landauer_bruecke(
    I_s_mev, d_atomic, chiral_sign=1.0, helicity_sign=1.0, ist_hexagonal=True, c_over_a=None
):
    """
    Wertet alle drei in Drehimpuls_Quantenport_Bridge.thy bewiesenen Pfade aus:
      Pfad 1 (explizit): N_dot -> n_dot -> J_L = hbar * n_dot, j_spin = e * n_dot
      Pfad 2 (Python)  : J_L_py -> j_spin_py = (J_L_py / hbar) * e
      Pfad 3 (Landauer): j_spin_G0 = (G_0 / 2) * (I_V / A_chan) mit G_0 = 2*e^2/h
    Fuer ist_hexagonal=True gilt A_chan = (2*sqrt(3)/(c/a)^2) * d_atomic^2
    (reduziert sich bei c_over_a=None bzw. sqrt(8/3) exakt auf 3*sqrt(3)/4 * d_atomic^2).
    """
    if not ist_hexagonal:
        geom_faktor = 1.0
    elif c_over_a is None:
        geom_faktor = 3.0 * math.sqrt(3.0) / 4.0
    else:
        geom_faktor = (2.0 * math.sqrt(3.0)) / (float(c_over_a) ** 2)
    a_chan = geom_faktor * (float(d_atomic) ** 2)
    vorzeichen = float(chiral_sign) * float(helicity_sign)

    # Spektrales Transportintegral I_V in Volt-Aequivalent vor der 1/(2*pi)-Division
    i_v_volt = (-float(I_s_mev) * 1e-3) * (2.0 * math.pi) * vorzeichen

    # Pfad 1: Explizite Quantenraten (h = 2*pi*hbar)
    n_dot_kanal = (E_CHARGE * i_v_volt) / H_PLANCK
    n_dot_flaeche = n_dot_kanal / a_chan
    j_l_explizit = HBAR_SI * n_dot_flaeche
    j_spin_explizit = E_CHARGE * n_dot_flaeche

    # Pfad 2: Kurzform aus Spinmodul.py / Spintronic.py
    j_l_py = ((-float(I_s_mev) * 1e-3) * E_CHARGE * vorzeichen) / a_chan
    j_spin_py = (j_l_py / HBAR_SI) * E_CHARGE

    # Pfad 3: Landauer-Quantenleitwert G_0 = 2*e^2/h
    j_spin_g0 = (0.5 * G_0_QUANTUM) * (i_v_volt / a_chan)

    # Schutz-Invariante gegen fehlerhafte doppelte 1/hbar-Division
    j_spin_doppel_hbar_falsch = ((j_l_py / HBAR_SI) / HBAR_SI) * E_CHARGE
    skalenfehler_faktor = abs(j_spin_doppel_hbar_falsch) / max(1e-30, abs(j_spin_explizit))

    return {
        "I_V_volt": float(i_v_volt),
        "A_chan_m2": float(a_chan),
        "N_dot_hz": float(n_dot_kanal),
        "J_L_explizit": float(j_l_explizit),
        "J_L_py": float(j_l_py),
        "j_spin_explizit": float(j_spin_explizit),
        "j_spin_py": float(j_spin_py),
        "j_spin_landauer_G0": float(j_spin_g0),
        "rel_port_abw": abs(j_spin_py - j_spin_g0) / max(1e-30, abs(j_spin_py)),
        "doppel_hbar_faktor": float(skalenfehler_faktor),
    }


def pruefe_gitter_shift_adjungiertheit_5g(
    solver, T_L=323.15, T_R=443.15, mu_L=15.0, ed_shift=-135.0, max_iter=80, tol=1e-16
):
    """
    Prüft Abschnitt 5G.2 (grid_shift_weighted_adjoint):
    Vergleicht die gleichförmige Rechtecksumme über beide Spinkanäle (verschwindet am
    SCBA-Fixpunkt bis auf Maschinengenauigkeit) mit dem Trapez-Randresiduum O(1/N).
    """
    res = solver.loese_selbstkonsistentes_system(
        T_L=T_L, T_R=T_R, mu_L=mu_L, ed_shift=ed_shift, max_iter=max_iter, tol=tol
    )
    rect_spin_res = abs(
        float(np.sum(res["J_s_spectrum"] + res["J_s_dn_spectrum"])) * solver.dE / (2.0 * math.pi)
    )
    return {
        "n_pts": res["grid_n_pts"],
        "dE_mev": float(solver.dE),
        "iterations": res["iterations"],
        "converged": res["converged"],
        "I_s_up_mev": res["I_s_mev"],
        "I_s_dn_mev": res["I_s_dn_mev"],
        "rect_adjoint_res_mev": float(rect_spin_res),
        "trapz_rand_res_mev": float(res["grid_conservation_res"]),
        "scba_clip_res_mev": float(res["scba_clip_res"]),
        "spin_scatter_phase_deg": math.degrees(res["spin_scatter_phase_rad"]),
        "energy_grid": res["energy_grid"],
        "J_s_spectrum": res["J_s_spectrum"],
        "J_s_dn_spectrum": res["J_s_dn_spectrum"],
    }

# =============================================================================
# 5. TERMINAL-SELBSTTEST MIT DEINEN KOBALT-PARAMETERN AUS SPINTRONIC.py
# =============================================================================
if __name__ == "__main__":
    try:
        from Spintronic import MATERIAL_PROPERTIES
        kobalt_props = MATERIAL_PROPERTIES["Kobalt-Einkristall (hcp)"]
        print("[Info] Original MATERIAL_PROPERTIES erfolgreich aus Spintronic.py geladen.")
    except ImportError:
        kobalt_props = {
            "density": 8900.0, "cp": 420.0, "alpha_v": 3.6e-5,
            "t_melt": 1495.0, "t_boil": 2927.0, "enthalpy": 7.0e6,
            "molar_mass": 0.058933, "nu_min": 3.0e11,
            "emissivity": 0.22, "gamma_mech": 0.15, "eta_em": 0.70,
            "d_atomic": 2.034e-10, "v_sound": 4720.0, "tau_ph": 2.0e-12,
            "omega_ph": 5.5e13, "theta_sh": 0.02,
            "Ku": 4.5e5, "Ms": 1.4e6, "t_curie": 1115.0,
            "lambda_sd": 38.0e-9,
        }

    standard_regler = {
        "d1_val": 0.1, "diam_val": 0.3, "theta_deg": 45.0,
        "oam_ell": 1, "sam_sigma": 1.0, "ambient_temp": 50.0,
        "gas_typ": "Iridium-Staub", "d_film_nm": 10.0, "d_ci_nm": 500.0,
    }

    negf_params = berechne_native_negf_parameter(kobalt_props)
    print("=" * 72)
    print("NEGF-CPASS VALIDIERUNGSLAUF: KOBALT-EINKRISTALL (hcp) BILAYER")
    print("=" * 72)
    print(f"Berechneter Hopping-Parameter t : {negf_params['t_mev']:.2f} meV")
    print(f"Berechneter Phononen-Cutoff hw0 : {negf_params['cutoff_mev']:.2f} meV")
    print("-" * 72)

    bridge_test = evaluiere_cpass_negf_aus_reglern(
        regler_werte=standard_regler,
        material_prop=kobalt_props,
        temp_front_k=450.0,
        temp_back_k=323.15,
        sigma_quasiparticles=1.2e7,
        b_total_tesla=1.5,
        psi_sq_condensate=0.0,
    )
    print("BRÜCKEN-AUSGABE FÜR SPINTRONIC.py (T_front=450 K, T_back=323.15 K):")
    print(f"  Effektives Chiralitäts-Alpha : {bridge_test['alpha_eff']:.3f}")
    print(f"  Valet-Fert eta_spin (10 nm)  : {bridge_test['eta_spin']:.4f} | SML zeta = {bridge_test['zeta_sml']:.4f}")
    print(f"  Drehimpulsstromdichte J_L    : {bridge_test['J_L']:.4e} N/m (J/m²)")
    print(f"  Induziertes ISHE-Feld E_cpass: {bridge_test['E_cpass']:.4e} V/m")
    print(f"  Rand-Umfangsspannung U_cpass : {bridge_test['U_cpass']:.4e} V")
    print(f"  SMR Lissajous-Modulation     : {bridge_test['cpass_mod']:.4e}")
    print(f"  SCBA-Klemmresiduum           : {bridge_test['scba_clip_res']:.3e} meV")
    print(f"  Kadanoff-Baym |I_s - I_ph|   : {bridge_test['conservation_res']:.3e} meV")
    print(f"  Mehrphonon-Gitter |I_up+I_dn|: {bridge_test['grid_conservation_res']:.3e} meV")
    print("=" * 72)

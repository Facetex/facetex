# FacetEx Commercial License Terms (Starter Template)

> *Note: This starter commercial summary outlines standard B2B dual-licensing terms for Indie/Team and Enterprise customers. Have qualified legal counsel review before signing custom Enterprise MSAs.*

## 1. License Grant
Upon full payment of the applicable annual subscription fee to **Kias Henry ("Licensor")**, Licensee receives a non-exclusive, non-transferable, worldwide commercial license to embed, compile, execute, and distribute **FacetEx** inside Licensee's proprietary closed-source software, internal quant/verification infrastructure, or commercial SaaS products **without the copyleft source-disclosure requirements of AGPL-3.0**.

## 2. Tiers
- **Indie & Team (`$990 / year`):** Up to 5 named developers and unlimited internal CI/production compute nodes owned by a single legal entity (non-OEM). Instant global checkout (Stripe Managed Payments — VAT/GST compliant in 80+ countries): https://buy.stripe.com/5kQ3cu4MG87z6Kp4CCebu00
- **Enterprise Site / OEM (`$12,000 / year`):** Unlimited developers and organization-wide deployment across one legal entity, optional air-gapped offline signed license keys (zero telemetry / zero phone-home), OEM redistribution rights under mutually signed schedule, and priority email/issue SLA.

## 3. LGPLv3 GNU GMP Compliance Guarantee
FacetEx dynamically links GNU GMP (`libgmp-10.dll`, `libgmp.so.10`, `libgmp.10.dylib`) per **LGPLv3 §4(d)(1)**. Licensee remains free to replace the shared GMP binary with any ABI-compatible build of GMP. No GPLv3 code (such as benchmark-only GLPK) is linked into `libfacetex` or distributed in commercial packages.

## 4. Zero-Trust Proof Verifier (`facetex/verify.py`)
The standalone pure-Python proof verifier `facetex/verify.py` (`facetex-verify`) may be freely redistributed to Licensee's auditors, regulators, and end customers so they can independently verify `.fxcert.json` proof artifacts.

## 5. Evaluation & Invoicing
- Free 30-day closed-source evaluation available upon request.
- Credit card checkout (with automated VAT/GST invoices) and B2B bank transfer / Purchase Order invoicing supported.
- Contact: `kiashenry@hotmail.com` *(update with your live licensing email before publishing)*.

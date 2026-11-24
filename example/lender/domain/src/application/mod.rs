//! The application: a process from a request for a loan to an accepted offer, or to an end
//! without one. The aggregate is in `aggregate`, and each command that changes it in a file of its
//! own.

pub mod accept_offer;
pub mod aggregate;
pub mod apply;
pub mod context;
pub mod decide;
pub mod expire;
pub mod record_kyc;
pub mod record_score;
